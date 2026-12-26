// node scripts/notebooks/mk-courses.mjs
// Generates the courses: notebooks/courses/<course>/<nn-lesson>.chalk and notebooks/courses.json, the
// list of projects the Courses tab shows (the courses, then the example notebooks as a collection).
// A lesson is short: a goal, worked examples to step through, a slider where a picture moves, and
// exercises the engine checks by normal form. Every cell is checked against the engine by
// `drive.mjs --check` (notebooks/golden/), so a lesson cannot quietly stop working.
// Inline code is written ‹like this› (template literals cannot hold backticks).
import { readFileSync, writeFileSync, mkdirSync } from "node:fs";

const r = String.raw;
const code = (text) => text.replace(/‹([^‹›\n]*)›/g, "`$1`").trim();

/** Exercises that offer more of their kind (↻ Another one): question → practice topic
 *  (apps/notebook/src/practice.ts; `practice.test.mjs` holds every topic named here to one there). */
const PRACTICE = {
  "minimize((b ∧ ¬t) ∨ (b ∧ t ∧ s) ∨ (¬b ∧ s ∧ t))": "logic.minimize", "equiv((p ∧ ¬q) ∨ (p ∧ q) ∨ (¬p ∧ q), p ∨ q)": "logic.equiv",
  "taut(p → (q → p))": "logic.taut", "taut((p → q) → (¬p → ¬q))": "logic.taut",
  "falsify((p → q) → p)": "logic.falsify", "equiv(¬(p → q), p ∧ ¬q)": "logic.equiv",
  "sat((a ↔ ¬b) ∧ (b ↔ (a ↔ b)))": "logic.knights", "sat(a ↔ (¬a ∧ ¬b))": "logic.knights",
  "nnf(¬(p ∨ ¬q))": "logic.nnf", "nnf(p → q)": "logic.nnf", "cnf((p ∧ q) ∨ r)": "logic.cnf", "cnf(¬(p ∧ q) ∧ (p ∨ q))": "logic.cnf",
  "dnf(p ∧ (q ∨ r))": "logic.dnf", "dnf((p ∧ q) ∨ (q ∧ r) ∨ (p ∧ r))": "logic.dnf",
  "diff(x^3, x)": "calculus.power", "diff(x^4 - 5x^2 + 2, x)": "calculus.power",
  "diff(x^3 * cos(x), x)": "calculus.product", "diff(exp(x) * cos(x), x)": "calculus.product",
  "diff(cos(x^3), x)": "calculus.chain", "diff(exp(x^2), x)": "calculus.chain", "diff((x^2 + 1)^3, x)": "calculus.chain",
  "subst(diff(x^2, x), x, 3)": "calculus.slope",
  "backprop((3w + b - 5)^2, [w, b], [1, 0])": "calculus.backprop",
  "integrate(4x^3, x)": "calculus.antiderivative", "integrate(cos(3x), x)": "calculus.antiderivative",
  "integrate(x, x, 0, 2)": "calculus.definite", "integrate(x^2, x, 1, 3)": "calculus.definite",
  "dot([1, 2, 3], [4, 5, 6])": "linear-algebra.dot", "[2, -1; 1, 1]*[3; -1]": "linear-algebra.matvec",
  "[0, -1; 1, 0]*[0, -1; 1, 0]": "linear-algebra.matmul", "[1, 2; 3, 4]*[0, 1; 1, 0]": "linear-algebra.matmul",
  "rref([2, 4, 6; 1, 3, 4])": "linear-algebra.rref", "rref([3, 1, 5; 1, 2, 5])": "linear-algebra.rref",
  "nullspace([3, 0, -1, 0; 8, 0, 0, -2; 0, 2, -2, -1])": "linear-algebra.balance", "nullspace([1, 0, -1, 0; 2, 0, 0, -1; 2, 1, 0, -2; 0, 1, -2, 0])": "linear-algebra.balance",
  "det([2, 1; 5, 3])": "linear-algebra.det2", "det([3, 6; 1, 2])": "linear-algebra.det2", "det([1, 0, 0; 0, 2, 0; 0, 0, 3])": "linear-algebra.det3",
  "(λx. λy. y) a b": "lambda.beta", "(λf. f a) (λx. x)": "lambda.beta", "(λx. x x) (λy. y)": "lambda.beta",
  "or false (not false)": "lambda.church",
  "infer: λx. λy. y": "lambda.infer", "infer: λf. λg. λx. g (f x)": "lambda.infer", "infer: λx. λf. f x": "lambda.infer",
};

/** A lesson being written: its cells, added in order. */
function lesson() {
  const cells = [];
  return {
    cells,
    sec: (title) => cells.push({ src: title, type: "section", showWork: false, label: null }),
    md: (text) => cells.push({ src: code(text), type: "markdown", showWork: false, label: null }),
    /** A math cell. `work`: show the steps; `step`: step through them from that many; `slider`: [min, max, step]. */
    m: (src, o = {}) => cells.push({
      src, showWork: !!(o.work || o.step !== undefined), label: null,
      ...(o.step !== undefined ? { stepwise: o.step } : {}),
      ...(o.slider ? { slider: { min: o.slider[0], max: o.slider[1], step: o.slider[2] }, mode: "raw" } : {}),
    }),
    /** An exercise: the question (its value is the answer), the prompt, the hints. */
    ex: (question, prompt, hints = [], o = {}) => cells.push({
      src: question, type: "exercise", prompt: code(prompt), ...(hints.length ? { hints: hints.map(code) } : {}),
      ...(o.hide ? { hideQuestion: true } : {}), ...(PRACTICE[question] ? { practice: PRACTICE[question] } : {}), ...(o.optional ? { optional: true } : {}), showWork: false, label: null,
    }),
    /** A Lean cell. */
    lean: (src) => cells.push({ src, type: "lean", showWork: false, label: null }),
    /** A scene: a picture told in beats (apps/notebook/src/scene.ts), its script as the cell's source. */
    sc: (script) => cells.push({ src: script.trim(), type: "scene", showWork: false, label: null }),
    /** A Lean exercise: the statement (ending `:= by`), the prompt, the author's proof (required: CI checks
     *  it), the hints, and `o.start`, the proof the reader starts from (`sorry` if absent). `o.optional`
     *  (for `ex` too): beyond the lesson, and not counted in its progress. `o.def`: a definition exercise,
     *  where the reader writes the definition the statement is about as well as the proof: `start` (what
     *  their definition starts as), `solution` (the author's: required, CI checks it) and `forbid` (what
     *  the definition may not use). */
    lx: (statement, prompt, proof, hints = [], o = {}) => cells.push({
      src: statement, type: "exercise", lean: true, prompt: code(prompt), leanSolution: proof,
      ...(o.start ? { leanStart: o.start } : {}), ...(hints.length ? { hints: hints.map(code) } : {}), ...(o.optional ? { optional: true } : {}),
      ...(o.def ? { leanDef: o.def.start, leanDefSolution: o.def.solution, ...(o.def.forbid?.length ? { leanForbid: o.def.forbid } : {}) } : {}), showWork: false, label: null,
    }),
  };
}

const courses = [];
/** A course: its lessons are written by `build`, one call of `add(file, title, blurb, write)` each.
 *  `app(file, title, blurb, write)` writes an application of the lesson added last: an optional
 *  notebook beside it, outside the course's order and progress, linked from it and leading back to it.
 *  `o.leanPrelude`: each lesson's Lean sees the Lean of the lessons before it (an application's, its
 *  own lesson's too). */
function course(id, title, blurb, level, build, o = {}) {
  const lessons = [];
  const write = (file, ltitle, lblurb, w) => { const L = lesson(); w(L); return { file, title: ltitle, blurb: lblurb, cells: L.cells }; };
  build((file, ltitle, lblurb, w) => { lessons.push(write(file, ltitle, lblurb, w)); },
    (file, atitle, ablurb, w) => { (lessons[lessons.length - 1].apps ??= []).push(write(file, atitle, ablurb, w)); });
  courses.push({ id, title, blurb, level, lessons, ...(o.leanPrelude ? { leanPrelude: true } : {}) });
}

// ---------------------------------------------------------------------------------------------------
/** Lesson 6's proof that every n ≥ 2 has a prime factor, the example's argument, given whole: the reader
 *  writes the statement (HasPrimeFactor) it proves. Each place it builds or takes apart a HasPrimeFactor
 *  finds the two facts by `assumption`, so either order of them in the reader's definition fits. */
const PRIME_FACTOR_PROOF = `  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases hc : ∃ a, a ∣ n ∧ 2 ≤ a ∧ a < n
    · -- n is not prime: n = a * b with 2 ≤ a < n
      obtain ⟨a, han, ha2, han'⟩ := hc
      -- the hypothesis for a: a has a prime factor p
      have ha := ih a han' ha2
      unfold HasPrimeFactor at ha ⊢
      obtain ⟨p, h1, h2⟩ := ha
      have hpa : p ∣ a := by assumption
      -- p divides a, and a divides n, so p divides n
      have hpn : p ∣ n := Nat.dvd_trans hpa han
      exact ⟨p, by assumption, by assumption⟩
    · -- n is prime: nothing from 2 to n - 1 divides it
      have hp : IsPrime n := by
        unfold IsPrime
        refine ⟨by omega, fun d hd => ?_⟩
        have hle : d ≤ n := Nat.le_of_dvd (by omega) hd
        have hd0 : d ≠ 0 := by
          intro h0
          rw [h0] at hd
          have := Nat.eq_zero_of_zero_dvd hd
          omega
        by_cases h1 : d = 1
        · exact Or.inl h1
        · by_cases h2 : d = n
          · exact Or.inr h2
          · exfalso
            exact hc ⟨d, hd, by omega, by omega⟩
      -- so n is its own prime factor
      have hnn : n ∣ n := Nat.dvd_refl n
      unfold HasPrimeFactor
      exact ⟨n, by assumption, by assumption⟩`;
/** Lesson 5's picture of induction: a row of dominoes, the step an arrow from each to the next, the base case a push. */
const dominoScene = (() => {
  const N = 8, ks = [...Array(N).keys()];
  const names = (p, n = N) => ks.slice(0, n).map((k) => `${p}${k}`).join(", ");
  return [
    `clock t from -1 to ${N + 1}`, "noaxes", `view -1.5, ${N + 0.5}, -0.8, 2.6`,
    // domino k tips over around t = k, until it leans on the next one
    ...ks.map((k) => `D${k} = segment(${k}, ${k} + 1.6*exp(i*(pi/2 - 0.675/(1 + exp(-8*(t - ${k})))))) thick color 1`),
    ...ks.map((k) => `L${k} = label(${k} - 0.35i, "P(${k})")`),
    ...ks.slice(0, N - 1).map((k) => `K${k} = arrow(${k + 0.15} + 2i, ${k + 0.85} + 2i) color 4`),
    "A = arrow(-1.2 + 1.4i, -0.1 + 1.4i) thick color 2",
    `> show ${names("D")}, ${names("L")} | A domino for each statement: $P(0)$, $P(1)$, $P(2)$, and so on. A domino down is a statement proved.`,
    `> show ${names("K", N - 1)} | The step, $P(n) \\to P(n+1)$ for every $n$: each domino stands where its fall knocks over the next. By itself it knocks nothing over.`,
    `> show A; play t to ${N + 1} in 6s | The base case: push the first. Then each falls in turn, however far along the line it stands.`,
  ].join("\n");
})();
/** Lesson 5's odd numbers as layers of a square: layer k is the 2k − 1 dots with max(x, y) = k − 1. */
const oddSquareScene = (() => {
  const layers = [1, 2, 3, 4, 5].map((k) => {
    const dots = [];
    for (let a = 0; a < k; a++) for (let b = 0; b < k; b++) if (Math.max(a, b) === k - 1) dots.push([`Q${k}_${dots.length}`, `point(${a} + ${b}i) thick color ${k}`]);
    return dots;
  });
  const show = (...ks) => ks.flatMap((k) => layers[k - 1].map(([n]) => n)).join(", ");
  return [
    "noaxes", "view -1, 5, -1, 5",
    ...layers.flat().map(([n, d]) => `${n} = ${d}`),
    `> show ${show(1)} | $1$.`,
    `> show ${show(2)} | Three more dots, round a corner: $1 + 3 = 4$, a $2 \\times 2$ square.`,
    `> show ${show(3)} | Five more: $1 + 3 + 5 = 9$, a $3 \\times 3$ square.`,
    `> show ${show(4, 5)} | Each odd number wraps the square in one more layer: the $n \\times n$ square plus $2n + 1$ dots is the $(n+1) \\times (n+1)$ one.`,
  ].join("\n");
})();

// ---------------------------------------------------------------------------------------------------
course("lean", "Lean from zero",
  "Lean before any course uses it: values and their types, functions, recursion, your own types, and then statements about your functions that Lean checks, for every input, and how to find the facts in its library that a proof needs.",
  "Start here", (add, app) => {

  add("01-calculator.chalk", "Lean as a calculator", "Ask Lean for values with #eval and for types with #check; numbers that stop at zero and numbers that do not; names for values.", ({ sec, md, lean, lx }) => {
    sec("Lean as a calculator");
    md(r`
> [!goal]
> Ask Lean for a value and for its type, and give a value a name.
`);
    md(r`Lean is a programming language and a proof checker in one. These lessons start with the programming: by the end you will write functions and have Lean check statements about them, for every input. Nothing to install: the Lean cells below run Lean in this page. The first time, it downloads Lean (a few hundred MB, kept by your browser).`);
    md(r`A Lean cell is Lean code. Lean checks it as you type, and what a line says appears beside it. ‹#eval› asks for a value:`);
    lean(r`#eval 2 + 3 * 4
#eval 7 / 2
#eval 7 % 2`);
    md(r`‹*› comes before ‹+›, as in arithmetic. ‹7 / 2› is ‹3›: these are whole numbers, and division drops the remainder, which ‹%› gives. Change a number and watch the answers change.`);
    sec("Every value has a type");
    md(r`‹#check› asks for a value's **type**: what kind of thing it is.`);
    lean(r`#check 3
#check (3 : Int)
#check "hello"
#check true`);
    md(r`‹Nat› is the natural numbers, $0, 1, 2, \ldots$, and a number is a ‹Nat› unless you say otherwise; ‹(3 : Int)› says otherwise, and ‹Int› has the negative numbers too. ‹String› is text, and ‹Bool› is ‹true› or ‹false›. The type matters:`);
    lean(r`#eval 2 - 5
#eval (2 : Int) - 5`);
    md(r`
> [!mistake]
> A ‹Nat› cannot go below zero, so ‹2 - 5› is ‹0›, not ‹-3›. It is a common surprise. When you need negative numbers, use ‹Int›.
`);
    md(r`Text and truth values have operations of their own: ‹++› joins strings, ‹.length› counts characters, comparisons give a ‹Bool›, and ‹&&› and ‹||› are "and" and "or".`);
    lean(r`#eval "Hello, " ++ "Lean"
#eval "Lean".length
#eval 3 < 5
#eval 3 == 4
#eval true && false`);
    sec("Names for values");
    md(r`‹def› gives a value a name, and its type after a colon. The name can then be used anywhere after it, in this cell or the ones below:`);
    lean(r`def answer : Nat := 42

#eval answer + 1`);
    sec("Exercises");
    md(r`Each exercise has three parts. You write the **definition** at the top, replacing ‹sorry› (Lean's word for "not written yet"). Under it is a **statement** about your definition, which you cannot change, and under that, the **check**, already written: ‹decide› computes both sides and compares them. When the check passes, the exercise is done. Until your definition is written, the check fails ("‹decide› failed"): Lean cannot compute with ‹sorry›. Some exercises rule out a shortcut, such as typing the answer itself; the exercise says which.`);
    lx(r`theorem minutes_ok : minutesInWeek = 10080 := by`, r`Define ‹minutesInWeek›, the number of minutes in a week, as a calculation: days times hours times minutes. (Typing ‹10080› is ruled out.)`, r`  decide`, [
      r`A week has 7 days, a day 24 hours, an hour 60 minutes.`,
      r`‹def minutesInWeek : Nat := 7 * 24 * 60›`,
    ], { start: "  decide", def: { start: "def minutesInWeek : Nat := sorry", solution: "def minutesInWeek : Nat := 7 * 24 * 60", forbid: ["10080"] } });
    lx(r`theorem balance_ok : balance = -15 := by`, r`You have 20 and spend 35. Define ‹balance› as that calculation. (Typing ‹-15› is ruled out.)`, r`  decide`, [
      r`‹20 - 35›. Its type is ‹Int›: as a ‹Nat›, ‹20 - 35› would be ‹0›.`,
    ], { start: "  decide", def: { start: "def balance : Int := sorry", solution: "def balance : Int := 20 - 35", forbid: ["-15"] } });
    md(r`
> [!summary]
> ‹#eval› computes a value and ‹#check› names its type. ‹Nat› stops at zero, ‹Int› does not; ‹String› is text and ‹Bool› is true or false. ‹def name : Type := value› names a value.
`);
    md(r`A name for one value is a start. The next lesson gives names to calculations that take inputs: functions.`);
  });

  add("02-functions.chalk", "Functions", "Definitions that take inputs, applying a function without parentheses, functions of several inputs and their types, and choosing with if.", ({ sec, md, lean, lx }) => {
    sec("Functions");
    md(r`
> [!goal]
> Define functions of one or more inputs, apply them, read their types, and choose between results with ‹if›.
`);
    md(r`A definition can take inputs. Each is written in parentheses with its type, and the result's type comes after the colon:`);
    lean(r`def square (n : Nat) : Nat := n * n

#eval square 7
#eval square (3 + 4)`);
    md(r`A function is applied by writing the input after it, with a space: ‹square 7›, not ‹square(7)›. Parentheses only group: ‹square (3 + 4)› squares 7, while ‹square 3 + 4› would square 3 and then add 4.`);
    md(r`A function of two inputs takes them one after the other:`);
    lean(r`def area (w h : Nat) : Nat := w * h

#eval area 3 4
#check (area)
#check (square)`);
    md(r`‹square› has the type ‹Nat → Nat›: it takes a ‹Nat› to a ‹Nat›. ‹area› has ‹Nat → Nat → Nat›: give it a ‹Nat›, then another, and you get a ‹Nat›.`);
    md(r`
> [!note] Typing the symbols
> Lean is full of symbols like ‹→›. In a Lean cell, type a backslash and a name, and it turns into the symbol as you keep typing: ‹\to› gives ‹→› (Lean also reads ‹->› as ‹→›), ‹\and› gives ‹∧›, ‹\ne› gives ‹≠›. For any symbol you meet, hover over it in a Lean cell: Lean shows how to type it.
`);
    sec("Functions without names");
    md(r`‹fun x => …› is a function with no name, handy where a function is needed only once, such as for ‹List.map›, which applies a function to every element of a list:`);
    lean(r`#eval (fun x => x + 1) 5
#eval [1, 2, 3].map square
#eval [1, 2, 3].map (fun x => 10 * x)`);
    sec("Choosing with if");
    md(r`‹if … then … else …› chooses between two results. Both must have the same type, and the ‹else› is not optional: a function must give a result for every input.`);
    lean(r`def absDiff (a b : Nat) : Nat := if a < b then b - a else a - b

#eval absDiff 3 10
#eval absDiff 10 3`);
    sec("Exercises");
    md(r`As before: write the definition, and the check below the statement computes the cases it lists.`);
    lx(r`theorem cube_ok : cube 2 = 8 ∧ cube 3 = 27 ∧ cube 10 = 1000 := by`, r`Define ‹cube›, which takes ‹n› to $n^3$.`, r`  decide`, [
      r`Look at ‹square› and multiply once more.`,
    ], { start: "  decide", def: { start: "def cube (n : Nat) : Nat := sorry", solution: "def cube (n : Nat) : Nat := n * n * n", forbid: [] } });
    lx(r`theorem max3_ok : max3 1 5 3 = 5 ∧ max3 9 2 4 = 9 ∧ max3 2 2 7 = 7 ∧ max3 4 4 4 = 4 := by`, r`Define ‹max3›, the largest of three numbers, with ‹if›. (Lean's ‹max› is ruled out.)`, r`  decide`, [
      r`One ‹if› can be inside another: ‹if a < b then (if b < c then c else b) else …›.`,
      r`When ‹a› is not less than ‹b›, compare ‹a› with ‹c›.`,
    ], { start: "  decide", def: { start: "def max3 (a b c : Nat) : Nat := sorry", solution: "def max3 (a b c : Nat) : Nat := if a < b then (if b < c then c else b) else (if a < c then c else a)", forbid: ["max", "Max.max"] } });
    lx(r`theorem isEven_ok : isEven 4 = true ∧ isEven 7 = false ∧ isEven 0 = true := by`, r`Define ‹isEven›, which says whether a number is even, as a ‹Bool›.`, r`  decide`, [
      r`‹n % 2› is the remainder on dividing by 2.`,
      r`‹==› compares and gives a ‹Bool›.`,
    ], { start: "  decide", def: { start: "def isEven (n : Nat) : Bool := sorry", solution: "def isEven (n : Nat) : Bool := n % 2 == 0", forbid: [] } });
    md(r`
> [!summary]
> ‹def f (x : A) : B := …› is a function from ‹A› to ‹B›, applied as ‹f x›; its type is ‹A → B›, and a function of two inputs has ‹A → B → C›. ‹fun x => …› is one without a name. ‹if … then … else …› chooses, and must give a result either way.
`);
    md(r`Every function so far does a fixed amount of work. The next lesson's functions call themselves, which is how a function handles a number or a list of any size.`);
  });

  add("03-recursion.chalk", "Pattern matching and recursion", "Defining a function case by case, functions that call themselves on something smaller, lists, and why Lean insists a recursive function stops.", ({ sec, md, lean, lx }) => {
    sec("Pattern matching and recursion");
    md(r`
> [!goal]
> Define functions case by case, on numbers and on lists, including functions that call themselves.
`);
    md(r`A function can be defined by cases on the shape of its input. Every natural number is either ‹0› or ‹n + 1› for a smaller ‹n›, so those are the two cases, each after a ‹|›:`);
    lean(r`def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

#eval fact 5`);
    md(r`‹fact (n + 1)› uses ‹fact n›: the function calls itself on a smaller number. That is **recursion**, and it ends because the numbers get smaller until they reach ‹0›, which needs no call. ‹fact 3› is ‹3 * fact 2›, which is ‹3 * (2 * fact 1)›, then ‹3 * (2 * (1 * fact 0))›, which is 6.`);
    md(r`
> [!mistake]
> Lean checks that every recursive function stops. One that calls itself on a *bigger* input is refused:

‹‹‹lean
def loop (n : Nat) : Nat := loop (n + 1)
-- error: fail to show termination for loop
‹‹‹

That is a feature: a function that never stopped would not give a value, and the proofs of later lessons depend on every function giving one.
`.replace(/‹‹‹/g, "```"));
    sec("Lists");
    md(r`A list is written ‹[3, 1, 4]›. Like a number, every list has one of two shapes: empty, ‹[]›, or a first element in front of the rest, ‹x :: xs› (read "x then xs"). A function on lists has those two cases:`);
    lean(r`def total : List Nat → Nat
  | [] => 0
  | x :: xs => x + total xs

#eval total [3, 1, 4, 1, 5]`);
    md(r`‹total [3, 1, 4]› is ‹3 + total [1, 4]›, then ‹3 + (1 + total [4])›, then ‹3 + (1 + (4 + total []))›, and ‹total []› is 0.`);
    sec("Exercises");
    lx(r`theorem sumTo_ok : sumTo 4 = 10 ∧ sumTo 10 = 55 ∧ sumTo 0 = 0 := by`, r`Define ‹sumTo›, where ‹sumTo n› is $0 + 1 + \cdots + n$, by recursion. (Division is ruled out, so not by a formula.)`, r`  decide`, [
      r`Two cases, ‹0› and ‹n + 1›. What is the sum up to ‹n + 1›, given the sum up to ‹n›?`,
      r`‹| n + 1 => sumTo n + (n + 1)›`,
    ], { start: "  decide", def: { start: "def sumTo : Nat → Nat\n  | 0 => sorry\n  | n + 1 => sorry", solution: "def sumTo : Nat → Nat\n  | 0 => 0\n  | n + 1 => sumTo n + (n + 1)", forbid: ["/"] } });
    lx(r`theorem count_ok : count 1 [3, 1, 4, 1, 5] = 2 ∧ count 9 [3, 1] = 0 ∧ count 2 [] = 0 := by`, r`Define ‹count x xs›, how many times ‹x› occurs in the list ‹xs›.`, r`  decide`, [
      r`Two cases: the empty list, and ‹y :: ys›.`,
      r`For ‹y :: ys›: add 1 if ‹y = x›, else 0, to the count in ‹ys›: ‹(if y = x then 1 else 0) + count x ys›.`,
    ], { start: "  decide", def: { start: "def count (x : Nat) : List Nat → Nat\n  | [] => sorry\n  | y :: ys => sorry", solution: "def count (x : Nat) : List Nat → Nat\n  | [] => 0\n  | y :: ys => (if y = x then 1 else 0) + count x ys", forbid: ["List.count", "countP"] } });
    lx(r`theorem fib_ok : fib 10 = 55 ∧ fib 1 = 1 ∧ fib 0 = 0 := by`, r`Define the Fibonacci numbers: ‹fib 0 = 0›, ‹fib 1 = 1›, and each after that is the sum of the two before it.`, r`  decide`, [
      r`Three cases: ‹0›, ‹1› and ‹n + 2›.`,
      r`‹| n + 2 => fib n + fib (n + 1)›: both calls are on smaller numbers.`,
    ], { start: "  decide", def: { start: "def fib : Nat → Nat\n  | 0 => sorry\n  | 1 => sorry\n  | n + 2 => sorry", solution: "def fib : Nat → Nat\n  | 0 => 0\n  | 1 => 1\n  | n + 2 => fib n + fib (n + 1)", forbid: [] } });
    md(r`
> [!note] A table would pass these
> The checks try a few inputs. A "definition" that lists those answers, ‹| 4 => 10 | 10 => 55 | _ => 0›, passes them too. Lesson 6 replaces checks like these with statements about *every* input, which no table can meet.
`);
    md(r`
> [!summary]
> A function can be defined by cases on its input's shape: ‹0› or ‹n + 1› for a number, ‹[]› or ‹x :: xs› for a list. A case may call the function on something smaller, and Lean checks that it does, so every function stops.
`);
    md(r`Numbers and lists are types Lean provides. The next lesson defines types of your own.`);
  });

  add("04-types.chalk", "Your own types", "inductive types, from a list of choices to trees, structures that bundle values, and functions on them by cases.", ({ sec, md, lean, lx }) => {
    sec("Your own types");
    md(r`
> [!goal]
> Define a type of your own, by its choices or by its parts, and write functions on it by cases.
`);
    md(r`‹inductive› defines a type by listing the ways to build one. The simplest lists a fixed set of choices:`);
    lean(r`inductive Weekday where
  | mon | tue | wed | thu | fri | sat | sun
  deriving Repr, DecidableEq

def Weekday.isWeekend : Weekday → Bool
  | .sat | .sun => true
  | _ => false

#eval Weekday.isWeekend .sat
#eval Weekday.wed.isWeekend`);
    md(r`‹deriving Repr› lets ‹#eval› show a ‹Weekday›, and ‹DecidableEq› lets Lean compare two. A function on it is a case per choice; ‹_› matches whatever the cases before did not. Naming it ‹Weekday.isWeekend› puts it with the type, so ‹Weekday.wed.isWeekend› works too.`);
    sec("Structures");
    md(r`‹structure› bundles values under names, as a point has two coordinates:`);
    lean(r`structure Point where
  x : Int
  y : Int
  deriving Repr

def Point.add (p q : Point) : Point := { x := p.x + q.x, y := p.y + q.y }

#eval Point.add { x := 1, y := 2 } { x := 10, y := -5 }`);
    sec("Trees");
    md(r`A choice can carry values, including values of the type being defined. A binary tree is either a ‹leaf› or a ‹node› with a left tree, a number and a right tree:`);
    lean(r`inductive Tree where
  | leaf
  | node (l : Tree) (v : Nat) (r : Tree)
  deriving Repr

def Tree.sum : Tree → Nat
  | .leaf => 0
  | .node l v r => l.sum + v + r.sum

def sample : Tree := .node (.node .leaf 1 .leaf) 2 (.node .leaf 3 .leaf)

#eval sample.sum`);
    md(r`‹Tree.sum› calls itself on the two smaller trees inside a node, as ‹total› did on the rest of a list.`);
    sec("Exercises");
    lx(r`theorem next_ok : Weekday.next .sun = .mon ∧ Weekday.next .fri = .sat ∧ Weekday.next .mon = .tue := by`, r`Define ‹Weekday.next›, the day after a day (Sunday's is Monday).`, r`  decide`, [
      r`A case for each of the seven days.`,
      r`Several cases fit on a line: ‹| .mon => .tue | .tue => .wed›.`,
    ], { start: "  decide", def: { start: "def Weekday.next : Weekday → Weekday\n  | d => sorry", solution: "def Weekday.next : Weekday → Weekday\n  | .mon => .tue | .tue => .wed | .wed => .thu | .thu => .fri\n  | .fri => .sat | .sat => .sun | .sun => .mon", forbid: [] } });
    lx(r`theorem count_ok' : sample.count = 3 ∧ Tree.leaf.count = 0 := by`, r`Define ‹Tree.count›, how many nodes a tree has.`, r`  decide`, [
      r`Like ‹Tree.sum›, but a node counts 1 whatever its number.`,
      r`‹| .node l _ r => l.count + 1 + r.count›`,
    ], { start: "  decide", def: { start: "def Tree.count : Tree → Nat\n  | .leaf => sorry\n  | .node l _ r => sorry", solution: "def Tree.count : Tree → Nat\n  | .leaf => 0\n  | .node l _ r => l.count + 1 + r.count", forbid: [] } });
    md(r`
> [!summary]
> ‹inductive› defines a type by the ways to build it: a list of choices, or choices that carry values, even of the same type (a tree). ‹structure› bundles named values. Functions on them go by cases, and call themselves on the smaller parts.
`);
    md(r`
> [!note] Application: a card game
> [Model a card game](#course=lean&lesson=4&app=1), an optional notebook beside this lesson, uses these types for something bigger: suits and ranks as choices, a card as a structure, a hand as a list, and the rules of a game as functions on them.
`);
    md(r`You can now write functions on numbers, lists and types of your own. The next lesson writes statements about them and has Lean check them.`);
  });

  app("04a-card-game.chalk", "Model a card game", "Suits and ranks as inductive types, a card as a structure, a hand as a list of cards, and the rules of a game as functions on them, checked with #eval and decide.", ({ sec, md, lean, lx }) => {
    sec("Model a card game");
    md(r`
> [!goal]
> Turn a familiar thing, a deck of cards, into Lean types, and its rules into functions on them.
`);
    md(r`An application of lesson 4, outside the course's order: nothing later depends on it. It uses what lessons 1 to 4 teach: ‹def›, ‹if›, recursion on lists, ‹inductive› and ‹structure›.`);
    sec("Suits and ranks");
    md(r`A suit is one of four choices, and a rank one of thirteen, so each is an ‹inductive› type that lists them, as ‹Weekday› listed the days:`);
    lean(r`inductive Suit where
  | clubs | diamonds | hearts | spades
  deriving Repr, DecidableEq

inductive Rank where
  | two | three | four | five | six | seven | eight | nine | ten
  | jack | queen | king | ace
  deriving Repr, DecidableEq`);
    md(r`Choices like these are better than numbers or strings for the same job. A suit stored as a ‹String› could be ‹"hearts"›, ‹"Hearts"› or ‹"hearst"›; a ‹Suit› can only be one of the four, and a function on it must say what it does for each.`);
    sec("A card");
    md(r`A card is a rank *and* a suit, so it is a ‹structure› with two fields:`);
    lean(r`structure Card where
  rank : Rank
  suit : Suit
  deriving Repr, DecidableEq

def aceOfSpades : Card := { rank := .ace, suit := .spades }

#eval aceOfSpades
#eval aceOfSpades.suit`);
    md(r`‹{ rank := .ace, suit := .spades }› builds a card, and ‹aceOfSpades.suit› reads one of its fields. ‹.ace› is short for ‹Rank.ace›: Lean knows from the field's type which one is meant.`);
    sec("Rules as functions");
    md(r`A rule of the game is a function. Which suits are red goes by cases on the suit; how high a rank is, by cases on the rank:`);
    lean(r`def Suit.isRed : Suit → Bool
  | .hearts | .diamonds => true
  | _ => false

def Rank.toNat : Rank → Nat
  | .two => 2 | .three => 3 | .four => 4 | .five => 5 | .six => 6
  | .seven => 7 | .eight => 8 | .nine => 9 | .ten => 10
  | .jack => 11 | .queen => 12 | .king => 13 | .ace => 14

def Card.beats (a b : Card) : Bool := a.rank.toNat > b.rank.toNat

#eval aceOfSpades.suit.isRed
#eval aceOfSpades.beats { rank := .king, suit := .hearts }`);
    md(r`‹Card.beats› compares two cards by rank, using ‹Rank.toNat›: one function built on another, as programs are.`);
    sec("A hand");
    md(r`A hand is a list of cards, so a function on a hand is a recursion on the list, as ‹total› was in lesson 3:`);
    lean(r`def hand : List Card :=
  [{ rank := .ace, suit := .spades }, { rank := .king, suit := .spades }, { rank := .five, suit := .hearts }]

def countSuit (s : Suit) : List Card → Nat
  | [] => 0
  | c :: cs => (if c.suit = s then 1 else 0) + countSuit s cs

#eval countSuit .spades hand`);
    md(r`‹c.suit = s› compares two suits; ‹deriving DecidableEq› is what lets ‹if› ask it. The same comparison as a ‹Bool› is ‹c.suit == s›, and ‹&&› is "and" on ‹Bool›s. Together they say whether every card of a hand has one suit:`);
    lean(r`def allSuit (s : Suit) : List Card → Bool
  | [] => true
  | c :: cs => c.suit == s && allSuit s cs

#eval allSuit .spades hand
#eval allSuit .spades [aceOfSpades]`);
    md(r`An empty hand has every card of any suit, since it has no card that is not: ‹allSuit s []› is ‹true›.`);
    sec("Exercises");
    md(r`Each exercise asks for a function; the statement below it checks it on examples, with ‹decide›. Until the function is written the check fails, and the panel says so.`);
    lx(r`theorem sameColor_ok : Card.sameColor aceOfSpades { rank := .two, suit := .clubs } = true ∧ Card.sameColor aceOfSpades { rank := .two, suit := .hearts } = false := by`, r`Define ‹Card.sameColor›: two cards have the same colour when both are red or both are not.`, r`  decide`, [
      r`Compare ‹a.suit.isRed› with ‹b.suit.isRed›.`,
      r`‹==› compares two ‹Bool›s too: ‹a.suit.isRed == b.suit.isRed›.`,
    ], { start: "  decide", def: { start: "def Card.sameColor (a b : Card) : Bool := sorry", solution: "def Card.sameColor (a b : Card) : Bool := a.suit.isRed == b.suit.isRed", forbid: [] } });
    lx(r`theorem points_ok : Rank.points .seven = 7 ∧ Rank.points .queen = 10 ∧ Rank.points .ace = 11 ∧ Rank.points .ten = 10 := by`, r`In blackjack, a number card counts its number, a jack, queen or king counts 10, and an ace 11. Define ‹Rank.points›.`, r`  decide`, [
      r`Three cases share 10: ‹| .jack | .queen | .king => 10›.`,
      r`For the number ranks, ‹Rank.toNat› already has the answer: a last case ‹| r => r.toNat› covers them all.`,
    ], { start: "  decide", def: { start: "def Rank.points : Rank → Nat\n  | r => sorry", solution: "def Rank.points : Rank → Nat\n  | .jack | .queen | .king => 10\n  | .ace => 11\n  | r => r.toNat", forbid: [] } });
    lx(r`theorem handPoints_ok : handPoints hand = 26 ∧ handPoints [] = 0 := by`, r`Define ‹handPoints›, the points of a whole hand: the sum of its cards' ‹Rank.points›, by recursion on the list. (Lean's ‹List.sum›, ‹map› and ‹foldl› are ruled out.)`, r`  decide`, [
      r`An empty hand has 0 points.`,
      r`‹c :: cs› has ‹c›'s points plus the points of ‹cs›: ‹c.rank.points + handPoints cs›.`,
    ], { start: "  decide", def: { start: "def handPoints : List Card → Nat\n  | [] => sorry\n  | c :: cs => sorry", solution: "def handPoints : List Card → Nat\n  | [] => 0\n  | c :: cs => c.rank.points + handPoints cs", forbid: ["sum", "map", "foldl", "foldr"] } });
    lx(r`theorem flush_ok : isFlush hand = false ∧ isFlush [aceOfSpades, { rank := .two, suit := .spades }] = true ∧ isFlush [] = true := by`, r`A hand is a **flush** when all its cards have one suit. Define ‹isFlush›, using ‹allSuit›. (Lean's ‹List.all› is ruled out.)`, r`  decide`, [
      r`Which suit should every card have? The first card's.`,
      r`‹| c :: cs => allSuit c.suit cs›, and an empty hand is a flush.`,
    ], { start: "  decide", def: { start: "def isFlush : List Card → Bool\n  | [] => sorry\n  | c :: cs => sorry", solution: "def isFlush : List Card → Bool\n  | [] => true\n  | c :: cs => allSuit c.suit cs", forbid: ["all"] } });
    md(r`
> [!summary]
> A thing with a fixed set of kinds is an ‹inductive› type of choices; a thing made of parts is a ‹structure›; a collection is a ‹List›. The rules are functions on them, by cases on the choices and by recursion on the lists, and ‹#eval› and ‹decide› check them on examples.
`);
    md(r`The checks here try a few hands. Lesson 5 proves statements about *every* value, such as that no rank is worth more than 11 points: ‹∀ r : Rank, r.points ≤ 11›, by ‹cases› on the rank.`);
  });

  add("05-statements.chalk", "Statements and first proofs", "theorem and example, rfl and decide, statements about every input, and the tactics omega, simp and cases.", ({ sec, md, lean, lx }) => {
    sec("Statements and first proofs");
    md(r`
> [!goal]
> State facts about values and functions, and prove them with Lean's first tactics.
`);
    md(r`Every exercise so far was a **statement** with a **proof**: ‹theorem name : statement := by decide›. A statement is something that is true or false; a proof is what convinces Lean. ‹example› is a theorem without a name.`);
    lean(r`example : 2 + 2 = 4 := by rfl
example : 2 + 2 = 4 := by decide
example : 3 < 5 ∧ 10 ≠ 11 := by decide`);
    md(r`After ‹by› come **tactics**, steps that build the proof. ‹rfl› says both sides compute to the same value. ‹decide› computes whether the statement is true, when it can be checked that way. ‹∧› is "and" and ‹≠› is "not equal".`);
    sec("Statements about every input");
    md(r`Most statements are about every input: ‹(n : Nat)› before the colon means "for every natural number ‹n›". Lean cannot try them all, so ‹decide› will not do. Some still hold by computing, others need a tactic that reasons:`);
    lean(r`theorem add_zero' (n : Nat) : n + 0 = n := by rfl
example (n : Nat) : 0 + n = n := by omega
example (xs : List Nat) : xs ++ [] = xs := by simp`);
    md(r`‹n + 0› computes to ‹n› from how ‹+› is defined, so ‹rfl› works; ‹0 + n› does not, and ‹omega›, which knows the arithmetic of ‹+›, ‹-›, ‹<› and multiplying by a number, proves it. ‹simp› rewrites with facts Lean already knows, here that appending ‹[]› changes nothing.`);
    md(r`Over a type with finitely many values, Lean can check every one. ‹decide› does it for ‹Bool›; for a type of your own, ‹cases› splits the goal into one case per value, and ‹<;> rfl› finishes each:`);
    lean(r`theorem not_not' : ∀ b : Bool, (!!b) = b := by decide

theorem next_not_same : ∀ d : Weekday, d.next ≠ d := by
  intro d
  cases d <;> decide`);
    md(r`‹∀ b : Bool, …› is "for every ‹b›". ‹intro d› takes "for every ‹d›" off the statement, leaving it for one ‹d› you know nothing about, and ‹cases d› splits that into seven goals, one per day. With the cursor in a proof, the panel's **Lean goals** tab shows what is left to prove, step by step: it is the best way to see what a tactic did.`);
    sec("Exercises");
    md(r`Now you write the proofs. The statements are fixed; replace each ‹sorry›.`);
    lx(r`theorem fact_five : fact 5 = 120 := by`, r`Prove that ‹fact 5› is 120 (‹fact› is from lesson 3).`, r`  decide`, [r`A statement about one value, which Lean can compute.`]);
    lx(r`theorem twice (n : Nat) : n + n = 2 * n := by`, r`Prove that adding a number to itself doubles it, for every ‹n›.`, r`  omega`, [r`It is about every ‹n›, so not ‹decide›. Which tactic knows the arithmetic of ‹+› and multiplying by a number?`]);
    lx(r`theorem week_round : ∀ d : Weekday, d.next.next.next.next.next.next.next = d := by`, r`Prove that seven days after any day is the same day (‹Weekday.next› is from lesson 4).`, r`  intro d
  cases d <;> rfl`, [
      r`‹intro d› takes "for every ‹d›" off the statement: prove it for a ‹d› you know nothing about.`,
      r`Then ‹cases d› gives one goal per day, and ‹<;> rfl› computes each.`,
    ]);
    lx(r`theorem xor_ok : ∀ a b, xor' a b = (a != b) := by`, r`Define ‹xor'›, true when exactly one of ‹a› and ‹b› is, with ‹if› (‹!=› and Lean's ‹xor› are ruled out). The statement covers every input: ‹Bool› has only four pairs, and ‹decide› tries them all.`, r`  decide`, [
      r`If ‹a› is true, the answer is ‹!b›; otherwise it is ‹b›.`,
    ], { start: "  decide", def: { start: "def xor' (a b : Bool) : Bool := sorry", solution: "def xor' (a b : Bool) : Bool := if a then !b else b", forbid: ["!=", "bne", "xor", "^^"] } });
    md(r`
> [!summary]
> A theorem is a statement and a proof. ‹rfl› and ‹decide› prove what computing settles; ‹omega› the arithmetic of ‹+› and ‹<›; ‹simp› by rewriting with known facts; ‹intro› and ‹cases› take a statement about every value apart into cases. A statement about every ‹Nat› cannot be checked by trying values: it needs a proof that covers them all.
`);
    md(r`The next lesson proves statements about every number and every list for the functions you wrote, by induction.`);
  });

  add("06-induction.chalk", "Proofs about your functions", "Induction on numbers and lists: a statement about every input, proved for the functions of lessons 3 and 4, so that a function meets its specification.", ({ sec, md, lean, lx }) => {
    sec("Proofs about your functions");
    md(r`
> [!goal]
> Prove that a recursive function meets its specification for every input, by induction.
`);
    md(r`Lesson 3 checked ‹sumTo› on a few inputs, and a table of answers would have passed. Here is a statement about every ‹n›: $2 \cdot (0 + 1 + \cdots + n) = n(n+1)$. Trying values cannot prove it; **induction** can.`);
    lean(r`theorem sumTo_formula (n : Nat) : 2 * sumTo n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumTo, Nat.mul_add, ih]
    grind`);
    md(r`‹induction n› splits the proof along the cases ‹sumTo› was defined by. The ‹zero› case is the statement for 0, which computes. The ‹succ k ih› case is the statement for ‹k + 1›, and it may use the statement for ‹k›, named ‹ih› (the induction hypothesis). That is the recursion run backwards: the definition builds ‹sumTo (k + 1)› from ‹sumTo k›, and the proof builds the fact for ‹k + 1› from the fact for ‹k›. ‹simp only [sumTo, …, ih]› unfolds one step of ‹sumTo› and uses ‹ih›, and ‹grind› finishes the algebra. Put the cursor on each line and watch the goal in the panel.`);
    md(r`A table of answers cannot pass this: whatever it does after its last entry, the statement is about those numbers too.`);
    sec("Induction on lists");
    md(r`A list is either ‹[]› or ‹x :: xs›, so induction on a list has those two cases, and the second may use the statement for ‹xs›:`);
    lean(r`theorem total_append (xs ys : List Nat) : total (xs ++ ys) = total xs + total ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp [total, ih]; omega`);
    sec("Exercises");
    lx(r`theorem fact_pos (n : Nat) : 0 < fact n := by`, r`Prove that ‹fact n› is never 0.`, r`  induction n with
  | zero => decide
  | succ k ih =>
    simp only [fact]
    exact Nat.mul_pos (Nat.succ_pos k) ih`, [
      r`By induction: ‹fact 0› computes; for ‹k + 1›, ‹simp only [fact]› leaves ‹0 < (k + 1) * fact k›.`,
      r`‹Nat.mul_pos› says a product of two positive numbers is positive: ‹exact Nat.mul_pos (Nat.succ_pos k) ih›.`,
    ], { start: "  induction n with\n  | zero => sorry\n  | succ k ih => sorry" });
    lx(r`theorem len_append (xs ys : List Nat) : len (xs ++ ys) = len xs + len ys := by`, r`Define ‹len›, the length of a list, by recursion (Lean's ‹length› is ruled out); then prove that the length of two lists joined is the sum of their lengths.`, r`  induction xs with
  | nil => simp [len]
  | cons x xs ih => simp [len, ih]; omega`, [
      r`The definition: ‹[]› has length 0, and ‹_ :: xs› one more than ‹xs›.`,
      r`The proof goes like ‹total_append›'s, with ‹len› in place of ‹total›.`,
    ], { start: "  induction xs with\n  | nil => sorry\n  | cons x xs ih => sorry", def: { start: "def len : List Nat → Nat\n  | [] => sorry\n  | _ :: xs => sorry", solution: "def len : List Nat → Nat\n  | [] => 0\n  | _ :: xs => len xs + 1", forbid: ["length"] } });
    lx(r`theorem mirror_count (t : Tree) : t.mirror.count = t.count := by`, r`Define ‹Tree.mirror›, which swaps the left and right of every node, then prove that mirroring keeps the number of nodes (‹Tree.count› is from lesson 4).`, r`  induction t with
  | leaf => rfl
  | node l v r ihl ihr => simp [Tree.mirror, Tree.count, ihl, ihr]; omega`, [
      r`The definition: a leaf stays a leaf; ‹.node l v r› becomes ‹.node r.mirror v l.mirror›.`,
      r`A tree has two smaller trees in a node, so the ‹node› case has two hypotheses, one for each.`,
    ], { start: "  induction t with\n  | leaf => sorry\n  | node l v r ihl ihr => sorry", def: { start: "def Tree.mirror : Tree → Tree\n  | .leaf => sorry\n  | .node l v r => sorry", solution: "def Tree.mirror : Tree → Tree\n  | .leaf => .leaf\n  | .node l v r => .node r.mirror v l.mirror", forbid: [] } });
    md(r`
> [!summary]
> Induction proves a statement for every number, or every list or tree, by following the cases the type is built from: a proof for the smallest case, and one for each bigger case that may use the statement for the parts inside it. A theorem about every input is a **specification**, and a function that meets it is correct on all of them, which no number of checks can show.
`);
    md(r`
> [!note] Application: a verified sort
> [A verified sort check](#course=lean&lesson=6&app=1), an optional notebook beside this lesson, proves that reversing a list twice gives it back, and that insertion sort is correct: its output is sorted and has the same numbers as its input, for every list.
`);
    md(r`One more lesson before the next course: these proofs used facts from Lean's library by name, ‹Nat.mul_pos›, ‹Nat.succ_pos›, ‹Nat.mul_add›. [Finding a theorem](#course=lean&lesson=7) is about how to find the one you need.`);
  });

  app("06a-verified-sort.chalk", "A verified sort check", "Reversing twice gives the list back, with a lemma; then insertion sort, and the three theorems that make it correct for every list: the same length, the same count of every number, and a sorted result.", ({ sec, md, lean, lx }) => {
    sec("A verified sort check");
    md(r`
> [!goal]
> Say what it means for a sorting function to be correct, and prove that insertion sort is, for every list.
`);
    md(r`An application of lesson 6, outside the course's order: nothing later depends on it. It uses induction on lists, ‹simp› and ‹omega› from lessons 5 and 6, and ‹len› and ‹count› from lessons 6 and 3; two new steps, a **lemma** and the tactic ‹split›, are explained where they come up.`);
    sec("Reversing twice");
    md(r`A warm-up. ‹rev› reverses a list: the reverse of ‹x :: xs› is the reverse of ‹xs› with ‹x› put at the end.`);
    lean(r`def rev : List Nat → List Nat
  | [] => []
  | x :: xs => rev xs ++ [x]

#eval rev [1, 2, 3]
#eval rev (rev [1, 2, 3])`);
    md(r`Reversing twice should give the list back, for every list. Try induction on ‹xs›: in the ‹cons x xs› case the goal is ‹rev (rev xs ++ [x]) = x :: xs›, and the hypothesis ‹ih : rev (rev xs) = xs› does not apply, because ‹rev› is applied to ‹rev xs ++ [x]›, not to ‹rev xs›. The proof needs a fact about reversing a list with something at its end. A fact proved on the way to another is a **lemma**:`);
    lean(r`theorem rev_snoc (xs : List Nat) (x : Nat) : rev (xs ++ [x]) = x :: rev xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp [rev, ih]`);
    md(r`With the lemma, ‹simp› can turn ‹rev (rev xs ++ [x])› into ‹x :: rev (rev xs)›, and then ‹ih› finishes it. That is the first exercise.`);
    sec("Insertion sort");
    md(r`Insertion sort sorts a list the way many people sort a hand of cards: take the cards one at a time and put each into its place among the ones already sorted. ‹ins x ys› puts ‹x› into a sorted list ‹ys›, before the first number at least as big; ‹isort› does that for each number in turn.`);
    lean(r`def ins (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: ins x ys

def isort : List Nat → List Nat
  | [] => []
  | x :: xs => ins x (isort xs)

#eval ins 4 [1, 3, 5, 7]
#eval isort [5, 2, 9, 1, 5, 6]`);
    sec("What correct means");
    md(r`A sort is correct when its output is in order. That alone is not enough:`);
    lean(r`def sorted : List Nat → Bool
  | [] => true
  | [_] => true
  | x :: y :: ys => x ≤ y && sorted (y :: ys)

def lazySort (_ : List Nat) : List Nat := []

#eval sorted (isort [3, 1, 2])
#eval sorted (lazySort [3, 1, 2])`);
    md(r`‹lazySort› throws the list away, and its empty output is sorted. A correct sort must also keep the numbers it was given: the output has the same length as the input, and each number occurs in it as many times as in the input (‹count› from lesson 3). Three theorems, each about every list, make the specification:

1. ‹len (isort xs) = len xs›
2. ‹count a (isort xs) = count a xs›, for every number ‹a›
3. ‹sorted (isort xs) = true›

The first two say ‹isort› rearranges its input without losing or adding a number; the third that the rearrangement is in order. No number of examples shows them; induction does.`);
    sec("Each theorem through a lemma");
    md(r`‹isort› is built from ‹ins›, so each theorem about ‹isort› goes through a lemma about ‹ins›. ‹ins› has an ‹if› in it, and a proof about it needs both branches. The tactic ‹split› does that: on a goal with an ‹if›, it gives one goal where the condition holds and one where it does not.`);
    md(r`The count lemma, as an example of ‹split›:`);
    lean(r`theorem count_ins (a x : Nat) (ys : List Nat) : count a (ins x ys) = count a (x :: ys) := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [ins]
    split
    · rfl
    · simp only [count] at *
      rw [ih]
      omega`);
    md(r`‹simp only [ins]› unfolds one step of ‹ins›, leaving its ‹if›; ‹split› makes the two cases. When ‹x ≤ y›, ‹ins› gave ‹x :: y :: ys›, which is ‹x :: (y :: ys)›, and ‹rfl› closes it. Otherwise it gave ‹y :: ins x ys›; ‹simp only [count] at *› unfolds ‹count› in the goal and in ‹ih› (‹at *› means everywhere), ‹rw [ih]› replaces the left side of ‹ih› with its right, and ‹omega› finishes the sums. The bullets ‹·› mark the two cases.`);
    md(r`The sorted lemma has more cases: inserting into a sorted list, the new number may land in front of the first or further along, and the list may be short. Here it is in full; you do not need to follow every line to use it.`);
    lean(r`theorem sorted_ins (x : Nat) (ys : List Nat) (h : sorted ys = true) : sorted (ins x ys) = true := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    cases ys with
    | nil => simp only [ins]; split <;> simp [sorted] <;> omega
    | cons z zs =>
      simp only [ins]
      split
      · simp_all [sorted]
      · simp only [sorted, Bool.and_eq_true, decide_eq_true_eq] at h
        have ih' := ih h.2
        simp only [ins] at ih' ⊢
        split
        · simp_all [sorted]; omega
        · simp_all [sorted]`);
    md(r`The hypothesis ‹(h : sorted ys = true)› before the colon makes this a statement *if ‹ys› is sorted*: inserting keeps a sorted list sorted. ‹have ih' := ih h.2› uses the induction hypothesis on the rest of the list, which ‹h› says is sorted too.`);
    sec("Exercises");
    md(r`Each statement is fixed; replace the ‹sorry›s. The **Lean goals** tab shows what is left at the cursor.`);
    lx(r`theorem rev_rev (xs : List Nat) : rev (rev xs) = xs := by`, r`Prove that reversing a list twice gives it back, using the lemma ‹rev_snoc›.`, r`  induction xs with
  | nil => rfl
  | cons x xs ih => simp [rev, rev_snoc, ih]`, [
      r`The ‹nil› case computes.`,
      r`In the ‹cons› case, give ‹simp› the definition, the lemma and the hypothesis: ‹simp [rev, rev_snoc, ih]›.`,
    ], { start: "  induction xs with\n  | nil => sorry\n  | cons x xs ih => sorry" });
    lx(r`theorem len_ins (x : Nat) (ys : List Nat) : len (ins x ys) = len ys + 1 := by`, r`Prove that ‹ins› makes a list one longer.`, r`  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [ins]
    split
    · rfl
    · simp [len, ih]`, [
      r`The ‹nil› case computes: ‹len [x]› is ‹0 + 1›.`,
      r`When ‹x ≤ y›, ‹ins› gave ‹x :: y :: ys›, and both sides compute to the same number: ‹rfl›.`,
      r`Otherwise it gave ‹y :: ins x ys›: unfold ‹len› and use ‹ih›, with ‹simp [len, ih]›.`,
    ], { start: "  induction ys with\n  | nil => sorry\n  | cons y ys ih =>\n    simp only [ins]\n    split\n    · sorry\n    · sorry" });
    lx(r`theorem len_isort (xs : List Nat) : len (isort xs) = len xs := by`, r`Prove the first theorem of the specification: sorting keeps the length.`, r`  induction xs with
  | nil => rfl
  | cons x xs ih => simp [isort, len_ins, len, ih]`, [
      r`‹isort (x :: xs)› is ‹ins x (isort xs)›, and ‹len_ins› says how long that is.`,
      r`‹simp [isort, len_ins, len, ih]›.`,
    ], { start: "  induction xs with\n  | nil => sorry\n  | cons x xs ih => sorry" });
    lx(r`theorem count_isort (a : Nat) (xs : List Nat) : count a (isort xs) = count a xs := by`, r`Prove the second: sorting keeps how many times each number occurs, using ‹count_ins›.`, r`  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [isort, count_ins, count, ih]`, [
      r`The same shape as ‹len_isort›, with ‹count_ins› in place of ‹len_ins›.`,
      r`‹simp only [isort, count_ins, count, ih]›.`,
    ], { start: "  induction xs with\n  | nil => sorry\n  | cons x xs ih => sorry" });
    lx(r`theorem sorted_isort (xs : List Nat) : sorted (isort xs) = true := by`, r`Prove the third: the output of ‹isort› is sorted, using ‹sorted_ins›.`, r`  induction xs with
  | nil => rfl
  | cons x xs ih => exact sorted_ins x (isort xs) ih`, [
      r`‹isort (x :: xs)› is ‹ins x (isort xs)›, and ‹ih› says ‹isort xs› is sorted.`,
      r`‹sorted_ins x (isort xs) ih› is exactly the proof: ‹exact sorted_ins x (isort xs) ih›.`,
    ], { start: "  induction xs with\n  | nil => sorry\n  | cons x xs ih => sorry" });
    md(r`
> [!summary]
> A specification says what a function must do for every input: for a sort, an output in order with the same numbers as the input. Each theorem about ‹isort› went through a lemma about ‹ins›, the function it is built from, and ‹split› took ‹ins›'s ‹if› apart. With the three proved, ‹isort› is correct on every list, which no test suite can show; ‹lazySort› passes the third theorem and fails the first two.
`);
  });

  add("07-finding-theorems.chalk", "Finding a theorem", "The facts in Lean's library and how to find the one a proof needs: #check, the naming convention that turns a statement into a name, the search tactics exact?, apply?, rw? and simp?, and Loogle and LeanSearch on the web.", ({ sec, md, lean, lx }) => {
    sec("Finding a theorem");
    md(r`
> [!goal]
> Find the fact a proof needs: guess its name from the statement, check it with ‹#check›, or have Lean search for it.
`);
    md(r`Proofs keep needing small facts. In an induction step, ‹2 ^ (k + 1)› has to become ‹2 ^ k * 2›; a product of two positive numbers has to be positive. Lean's library has thousands of facts like these, each a theorem with a name: lesson 6 used ‹Nat.mul_pos› and ‹Nat.succ_pos›. This lesson is about finding the one you need, in three ways: guess its name, ask Lean to search, or search the web.`);
    sec("A theorem is a fact with a name");
    md(r`‹#check› followed by a theorem's name shows what it states:`);
    lean(r`#check Nat.pow_succ
#check Nat.mul_comm
#check Nat.mul_pos`);
    md(r`Read ‹Nat.pow_succ (n m : Nat) : n ^ m.succ = n ^ m * n› as "for every ‹n› and ‹m›, $n^{m+1} = n^m \cdot n$". ‹m.succ› is ‹m + 1›, the *successor* of ‹m›; the two are the same number to Lean. ‹Nat.mul_pos {n m : Nat} (hn : 0 < n) (hm : 0 < m) : 0 < n * m› has hypotheses: give it a proof that ‹0 < n› and one that ‹0 < m›, and it gives back a proof that ‹0 < n * m›. Arguments in braces, like ‹{n m : Nat}› here, are ones Lean works out by itself from the others.`);
    md(r`There are two common ways to use one. ‹rw [Nat.pow_succ]› rewrites the goal, replacing what matches the left side with the right side. ‹exact Nat.mul_comm a b› gives the theorem, for these ‹a› and ‹b›, as the whole proof: a theorem is a function from its arguments to a proof.`);
    lean(r`example (k : Nat) : 2 ^ (k + 1) = 2 ^ k * 2 := by
  rw [Nat.pow_succ]

example (a b : Nat) : a * b = b * a := by
  exact Nat.mul_comm a b

example (a b : Nat) (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  exact Nat.mul_pos ha hb`);
    sec("Names say what the theorem states");
    md(r`The names are not arbitrary. Lean's library, and Mathlib beside it, name a theorem after its statement, so that you can often guess the name from the statement:

1. The type comes first, as a namespace: ‹Nat.› for facts about natural numbers, ‹List.› for lists, ‹Bool.›, ‹Int.›.
2. Then the statement, read from left to right, each symbol as a word, the words joined with ‹_›: ‹n ^ (m + 1) = …› is ‹pow_succ›, a power of a successor. For an equation the name usually describes only the left side, the side you start from; the right side is what it becomes.
3. A function applied to something is named from the outside in: ‹(as ++ bs).length = as.length + bs.length› is ‹List.length_append›, the length of an append.
4. The order of the words is the order of the symbols, so ‹Nat.zero_add : 0 + n = n› and ‹Nat.add_zero : n + 0 = n› are two different theorems, and so are ‹Nat.two_mul : 2 * n = n + n› and ‹Nat.mul_two : n * 2 = n + n›.

The words for symbols:

- arithmetic: ‹+› is ‹add›, ‹-› ‹sub›, ‹*› ‹mul›, ‹/› ‹div›, ‹%› ‹mod›, ‹^› ‹pow›;
- numbers: ‹0› is ‹zero›, ‹1› ‹one›, ‹2› ‹two›, and ‹n + 1› (or ‹n.succ›) ‹succ›;
- comparisons: ‹≤› is ‹le›, ‹<› ‹lt›, ‹=› ‹eq›, ‹≠› ‹ne›, ‹0 < x› ‹pos›, ‹∣› (divides) ‹dvd›;
- logic: ‹¬› is ‹not›, ‹∧› ‹and›, ‹∨› ‹or›, ‹↔› ‹iff›;
- lists: ‹++› is ‹append›, ‹x :: xs› ‹cons›, ‹[]› ‹nil›.

‹≥› and ‹>› are written the other way round, as ‹≤› and ‹<›, so a theorem's name says ‹le› or ‹lt›. Words for the kind of fact:

- ‹comm›, the order swapped: ‹Nat.mul_comm : n * m = m * n›;
- ‹assoc›, the grouping changed: ‹Nat.add_assoc : n + m + k = n + (m + k)›;
- ‹self›, something with itself: ‹Nat.sub_self : n - n = 0›;
- ‹cancel›, something undone: ‹Nat.add_sub_cancel : n + m - m = n›;
- ‹left› and ‹right›, which side: ‹Nat.add_left_cancel : n + m = n + k → m = k›;
- ‹refl›, ‹trans› and ‹antisymm›, the laws of an order: ‹Nat.le_trans : n ≤ m → m ≤ k → n ≤ k›;
- ‹iff›, a statement that is an ‹↔›: ‹Nat.lt_succ_iff : m < n.succ ↔ m ≤ n›;
- a ‹'› at the end, a variant of the name without it: ‹Nat.pow_succ' : m ^ n.succ = m * m ^ n›.
`);
    md(r`A theorem with hypotheses is named after its conclusion, then ‹of›, then the hypotheses in order: ‹Nat.lt_of_le_of_lt : n ≤ m → m < k → n < k› is "‹lt› from ‹le› and ‹lt›", and ‹Nat.le_of_lt_succ : m < n.succ → m ≤ n› is "‹le› from ‹lt› of a ‹succ›". A hypothesis that only says when the fact applies is often left out of the name: ‹Nat.sub_add_cancel (h : m ≤ n) : n - m + m = n›.`);
    md(r`So to find a fact, write down its statement, read it as words, guess, and check the guess with ‹#check›. A wrong guess gets ‹Unknown constant›, and costs nothing:`);
    lean(r`#check Nat.add_sub_cancel
#check Nat.lt_of_le_of_lt
#check List.length_append
#check List.reverse_reverse`);
    md(r`
> [!tip] Let the editor finish the name
> Type a namespace and the start of a guess, ‹Nat.pow_›, and press ‹Ctrl+Space›: the editor lists the names that start that way, with the statement of the one selected beside the list. Moving down the list is a quick way to read what a part of the library offers.
`);
    sec("Ask Lean to search");
    md(r`When the guess fails, Lean can search. Put one of these tactics where the proof goes:

- ‹exact?› looks for a single theorem that, given the hypotheses you have, proves the goal outright.
- ‹apply?› looks for theorems whose conclusion fits the goal, and lists each with the goals it would still leave you. Use it when no one theorem finishes the proof.
- ‹rw?› looks for an equation that rewrites the goal.
- ‹simp?› runs ‹simp›, then says which facts it used, as a ‹simp only [ … ]› to paste in its place.

Each one answers with a message under its line that starts **Try this:**, followed by the proof it found. Put that proof in place of the search: it says which theorem did it, for next time, and a search can take seconds each time Lean checks the cell again.`);
    lean(r`example (n m : Nat) : n * m = m * n := by exact?

example (a b c : Nat) (h1 : a ≤ b) (h2 : b < c) : a < c := by exact?

example (a b : Nat) (h : b ≤ a) : a - b + b = a := by exact?

example (a b : Nat) : a + b - b = a := by simp?`);
    md(r`The answers are ‹exact Nat.mul_comm n m›, ‹exact Nat.lt_of_le_of_lt h1 h2›, ‹exact Nat.sub_add_cancel h› and ‹simp only [Nat.add_sub_cancel]›. The search uses what is in scope: the second and third answers are the theorem applied to the hypotheses ‹h1›, ‹h2› and ‹h›. Without ‹h› the third is false, ‹0 - 1 + 1› is ‹1›, and ‹exact?› finds nothing.`);
    md(r`
> [!mistake]
> ‹exact?› finds a theorem only when it is one step away. Asked for ‹2 ^ 3 ≤ 2 ^ k› with ‹h : 3 ≤ k›, it gives up: the theorem, ‹Nat.pow_le_pow_right›, also needs a proof that ‹2 > 0›. ‹apply?› finds it, as ‹refine Nat.pow_le_pow_right ?_ h› with the goal ‹2 > 0› left over, which ‹by decide› proves: ‹exact Nat.pow_le_pow_right (by decide) h›. And when the goal is not quite a library fact, take it apart first: ‹rw› it into the form a theorem has, or prove the missing step with ‹have›, then search again.
`);
    md(r`The search also finds your own theorems, and the ones from earlier lessons: a theorem you proved is in the library too, from then on. Now and then that gives a strange answer. Asked for ‹2 ^ (k + 1) = 2 ^ k * 2›, ‹exact?› here answers with lesson 5's ‹add_zero'›, which says ‹n + 0 = n›: Lean computes both sides of the goal to the same thing, so a theorem about ‹x = x›, in disguise, fits. An answer like that means ‹rfl› would have done; for a proof a reader can follow, ‹rw [Nat.pow_succ]› says what happened.`);
    sec("Search on the web");
    md(r`Two search engines on the web cover Lean's library and Mathlib:

- [Loogle](https://loogle.lean-lang.org) searches by the shape of a statement. ‹?n * ?m = ?m * ?n› finds ‹Nat.mul_comm›: ‹?n› stands for any term, the same name for the same term, and ‹_› for anything at all. A name in quotes searches names, as ‹"pow_succ"› does, and a constant such as ‹Nat.pow› finds the facts that mention it. Join several with commas to ask for all of them at once: ‹Nat.pow, ?a ^ (?b + 1)›.
- [LeanSearch](https://leansearch.net) takes a sentence: "a power with exponent n plus one is the power times the base".

Both search Mathlib too, which this page's Lean does not have: it has Lean's core library alone. A result in a module whose name starts ‹Init.› works here; one in ‹Mathlib.› does not. Mathlib's facts about every kind of number usually have no namespace (‹mul_comm›, ‹pow_succ›); the core library's facts about ‹Nat› are in ‹Nat.› (‹Nat.mul_comm›, ‹Nat.pow_succ›). Mathlib's guide to its [naming conventions](https://leanprover-community.github.io/contribute/naming.html) covers the rules of this lesson and more.`);
    sec("Exercises");
    md(r`Each proof needs one or two facts from the library. Guess the name from the statement and check it with ‹#check› in a cell of your own, or search; then write the proof with the name, not the search.`);
    lx(r`theorem mul_swap (a b : Nat) : a * b = b * a := by`, r`Prove that multiplying in the other order gives the same product.`, r`  exact Nat.mul_comm a b`, [
      r`Multiplication, ‹mul›, with the order swapped. Which word means "the order swapped"?`,
      r`‹Nat.mul_comm›: ‹exact Nat.mul_comm a b›.`,
    ]);
    lx(r`theorem mul_over_add (a b c : Nat) : a * (b + c) = a * b + a * c := by`, r`Prove that multiplying a sum multiplies each of its terms. ‹omega› cannot: it knows multiplying by a number, not by ‹a›.`, r`  exact Nat.mul_add a b c`, [
      r`Read the left side from left to right: a ‹mul› whose right side is an ‹add›.`,
      r`‹Nat.mul_add›: ‹exact Nat.mul_add a b c›. (‹Nat.left_distrib› is another name for it.)`,
    ]);
    lx(r`theorem lt_chain (a b c : Nat) (h1 : a ≤ b) (h2 : b < c) : a < c := by`, r`Prove ‹a < c› from ‹a ≤ b› and ‹b < c›, with the theorem that says so (‹omega› would do it, but find the name).`, r`  exact Nat.lt_of_le_of_lt h1 h2`, [
      r`The conclusion first, then ‹of›, then the hypotheses in order.`,
      r`‹Nat.lt_of_le_of_lt›, applied to the two hypotheses: ‹exact Nat.lt_of_le_of_lt h1 h2›.`,
    ]);
    lx(r`theorem two_pow_pos' (n : Nat) : 0 < 2 ^ n := by`, r`Prove that a power of two is never 0. ‹omega› cannot: to it, ‹2 ^ n› is a number it knows nothing about.`, r`  exact Nat.pow_pos (by decide)`, [
      r`‹0 < x› is ‹pos›, and ‹x› is a ‹pow›. ‹#check Nat.pow_pos› shows what that theorem needs.`,
      r`‹Nat.pow_pos› needs a proof that the base is positive, ‹0 < 2›, which ‹by decide› gives: ‹exact Nat.pow_pos (by decide)›. (‹exact?› finds ‹Nat.two_pow_pos n›, made for this case.)`,
    ]);
    lx(r`theorem pow_step (b k : Nat) : b ^ (k + 1) = b * b ^ k := by`, r`Prove $b^{k+1} = b \cdot b^k$. ‹Nat.pow_succ› has the product in the other order.`, r`  rw [Nat.pow_succ, Nat.mul_comm]`, [
      r`‹rw [Nat.pow_succ]› leaves ‹b ^ k * b = b * b ^ k›: one more theorem swaps the product.`,
      r`‹rw [Nat.pow_succ, Nat.mul_comm]›. Or the variant with a ‹'›: ‹exact Nat.pow_succ'›.`,
    ]);
    lx(r`theorem rev_append_length (xs ys : List Nat) : (xs ++ ys).reverse.length = xs.length + ys.length := by`, r`Prove that reversing two lists joined keeps the sum of their lengths, with ‹rw› and two theorems about ‹List›.`, r`  rw [List.length_reverse, List.length_append]`, [
      r`From the outside in: first the ‹length› of a ‹reverse›, then the ‹length› of an ‹append›.`,
      r`‹rw [List.length_reverse, List.length_append]›.`,
    ]);
    md(r`
> [!summary]
> A fact in Lean's library is a theorem with a name, and ‹#check› shows what it states. The name is the statement read as words: the type's namespace, then the symbols from left to right (‹pow_succ›, ‹length_append›), a word for the kind of fact (‹comm›, ‹assoc›, ‹cancel›), and ‹of› before the hypotheses. When guessing fails, ‹exact?›, ‹apply?›, ‹rw?› and ‹simp?› search, and Loogle and LeanSearch search on the web; keep the name they find, not the search.
`);
    md(r`That is everything the next course assumes. [Logic and proof technique](#course=logic) uses Lean from its third lesson on, for proofs about logic, numbers and the functions you define there.`);
  });
}, { leanPrelude: true });

course("logic", "Logic and proof technique",
  "Propositions and truth tables, normal forms, proofs as Lean tactics, quantifiers, three kinds of induction, relations and well-founded termination: the toolkit every later course uses.",
  "Discrete mathematics", (add, app) => {

  add("01-truth-tables.chalk", "Propositions and truth tables", "Why “if … then” is defined the way it is, truth tables, tautologies, and satisfying assignments as witnesses.", ({ sec, md, m, ex }) => {
    sec("Propositions and truth tables");
    md(r`
> [!goal]
> Decide whether a formula is always, sometimes or never true, and point to the row that shows it.
`);
    md(r`
> [!try]
> "If it rains, I bring an umbrella." Four days: rain and an umbrella, rain and none, dry and an umbrella, dry and none. On which of them did I break my word?
`);
    md(r`Only on the second. The promise says nothing about dry days, so they cannot break it. Hold on to that: it is what "if … then" means in logic.`);
    md(r`
> [!definition] Proposition, connective
> A **proposition** is a statement that is either true or false. Variables $p, q, r$ stand for propositions, and **connectives** build bigger ones: $\lnot p$ (not), $p \land q$ (and), $p \lor q$ (or), $p \to q$ (if … then), $p \leftrightarrow q$ (if and only if). $\top$ is true and $\bot$ is false.
`);
    md(r`Type the glyphs, or their ASCII spellings: ‹!p›, ‹p && q›, ‹p || q›, ‹p -> q›, ‹p <-> q›, ‹true›, ‹false›. A cell with a connective in it is a logic cell.`);
    m("p && q -> p");
    md(r`A connective is defined by its value for each combination of values of its parts. For "and" and "or" there is nothing to argue about:`);
    m("truthtable(p ∧ q)");
    m("truthtable(p ∨ q)");
    sec(`What "if … then" has to mean`);
    md(r`$p \to q$ is false when $p$ is true and $q$ false: rain and no umbrella. The rows with $p$ false are settled by how mathematics uses "if … then". "Every multiple of 4 is even" means: for every $n$, if $4 \mid n$ then $n$ is even. That is true, so the implication must be true for every $n$, the ones that are not multiples of 4 included. Read ‹∀ n ∈ 1..12› as "for every $n$ from 1 to 12" (lesson 4 is about it):`);
    m("∀ n ∈ 1..12, 4 ∣ n → even(n)");
    md(r`
> [!try]
> Two natural guesses for "if $p$ then $q$" are "$p$ and $q$" and "$p$ if and only if $q$". Predict the $n$ at which each one makes this true statement false, then look.
`);
    m("∀ n ∈ 1..12, 4 ∣ n ∧ even(n)", { work: true });
    m("∀ n ∈ 1..12, 4 ∣ n ↔ even(n)", { work: true });
    md(r`"And" fails at $n = 1$, where $p$ and $q$ are both false; "if and only if" fails at $n = 2$, where $p$ is false and $q$ true. For "every multiple of 4 is even" to come out true, both of those rows must be true. The table is forced: false in the one row that breaks the promise, true in the other three.`);
    md(r`
> [!definition] Implication
> $p \to q$ is false exactly when $p$ is true and $q$ is false. When $p$ is false it is true whatever $q$ is (**vacuously** true): a dry day keeps the promise.
`);
    m("truthtable(p → q)");
    sec("Truth tables");
    md(r`A formula's **truth table** lists every assignment of true and false to its variables, one row each, with the formula's value. One variable needs 2 rows, two need 4.`);
    md(r`
> [!try]
> How many rows does a formula in $p$, $q$ and $r$ need? One in 10 variables?
`);
    m("truthtable((p → q) ∧ (q → r) → (p → r))");
    md(r`Each new variable doubles the count, since every old row appears once with it true and once with it false: $n$ variables make $2^n$ rows, and 10 make 1024. This formula is true in all 8 rows: if $p$ gives $q$ and $q$ gives $r$, then $p$ gives $r$, whatever $p$, $q$ and $r$ say.`);
    sec("Tautologies and counterexamples");
    md(r`
> [!definition] Tautology, satisfiable, contradiction
> A formula is a **tautology** when every row is true, **satisfiable** when some row is, and a **contradiction** when none is. A row where it is false is a **counterexample**; a row where it is true is a **witness**.
`);
    md(r`
> [!try]
> $(p \to q) \lor (q \to p)$ says "of any two statements, one implies the other". That sounds false. Is it a tautology? Decide before you look.
`);
    md(r`‹taut› decides by the table; when the answer is ⊥, the step names a row that falsifies the formula.`);
    m("taut((p → q) ∨ (q → p))", { work: true });
    md(r`It is: if $q$ is true then $p \to q$ is, and if $q$ is false then $q \to p$ is. The implication of logic asks only about truth values, never about a connection between $p$ and $q$. A single implication is not a tautology, and the step shows the row that breaks it:`);
    m("taut(p → q)", { work: true });
    md(r`‹sat› gives a witness, as a map from each variable to its value, or ⊥ when there is none; ‹falsify› gives a counterexample the same way.`);
    m("sat((p ∨ q) ∧ ¬p)", { work: true });
    m("sat(p ∧ ¬p)");
    m("falsify(p ∧ q → r)");
    sec("The converse and the contrapositive");
    md(r`
> [!mistake]
> A common slip is to read $p \to q$ as saying $q \to p$ as well (the **converse**). "If $n$ is divisible by 4 then $n$ is even" is true; "if $n$ is even then $n$ is divisible by 4" is not ($n = 2$). ‹equiv› decides whether two formulas have the same table, and names a row where they differ:
`);
    m("equiv(p → q, q → p)", { work: true });
    md(r`What does follow is the **contrapositive** $\lnot q \to \lnot p$: if $q$ failed, $p$ cannot have held, or the promise was broken. That is why a proof "suppose not $q$ … then not $p$" proves $p \to q$.`);
    m("equiv(p → q, ¬q → ¬p)");
    sec("Exercises");
    md(r`Answer ‹true› or ‹false› (or ⊤, ⊥) for ‹taut› and ‹equiv›. For ‹sat› and ‹falsify›, give an assignment, as a map such as ‹{p ↦ true, q ↦ false}› or as a conjunction of literals such as ‹p ∧ ¬q›; any assignment that works is right. Where a formula is asked for, any formula with the right truth table is right.`);
    ex("taut(p → (q → p))", r`Is $p \to (q \to p)$ a tautology?`, [
      r`The only way an implication fails is a true premise and a false conclusion. Can $q \to p$ be false while $p$ is true?`,
    ]);
    ex("taut((p → q) → (¬p → ¬q))", r`Is $(p \to q) \to (\lnot p \to \lnot q)$ a tautology? (This is the converse in disguise.)`, [
      r`Look for $p$ false and $q$ true.`,
    ]);
    ex("falsify((p → q) → p)", r`Find a counterexample to $(p \to q) \to p$: an assignment that makes it false.`, [
      r`The conclusion $p$ has to be false. What does that make $p \to q$?`,
    ]);
    ex("equiv(¬(p → q), p ∧ ¬q)", r`Are $\lnot(p \to q)$ and $p \land \lnot q$ equivalent?`, [
      r`$p \to q$ is false in exactly one row.`,
    ]);
    ex("¬(p ↔ q)", r`Invent a connective: write a formula that is true when exactly one of $p$, $q$ is true ("exclusive or").`, [
      r`"At least one" is $p \lor q$. Which row of $p \lor q$ is true but should not be?`,
      r`Rule that row out: $(p \lor q) \land \lnot(\ldots)$.`,
    ], { hide: true });
    sec("Knights and knaves");
    md(r`
> [!example] A puzzle as a satisfiability question
> On an island, every person is either a **knight**, who always tells the truth, or a **knave**, who always lies. Each person is one or the other on their own: two people can both be knights, both be knaves, or one of each. You meet Ann and Bob. Ann says "Bob is a knave". Bob says "Ann and I are of the same kind".
`);
    md(r`To put the puzzle to ‹sat›, give each person a variable: $a$ means "Ann is a knight" and $b$ means "Bob is a knight", so $\lnot a$ means "Ann is a knave". Then each statement becomes a formula in two steps.`);
    md(r`
1. **What is said, as a formula.** "Bob is a knave" is $\lnot b$. "Ann and I are of the same kind" says that both are knights or both are knaves, which is $a \leftrightarrow b$.
2. **Tied to the speaker.** If Ann is a knight, what she says is true; if she is a knave, it is false. Either way, what she says is true exactly when she is a knight: $a \leftrightarrow \lnot b$. In the same way, Bob's statement gives $b \leftrightarrow (a \leftrightarrow b)$.
`);
    md(r`Every assignment that makes both formulas true is a way the island could be, so ‹sat› of their conjunction finds who is who (and ⊥ would mean the story is impossible).`);
    ex("sat((a ↔ ¬b) ∧ (b ↔ (a ↔ b)))", r`Who is a knight and who is a knave? Give the assignment to $a$ and $b$ that makes both statements true: a map such as ‹{a = false, b = false}› (both knaves), or the same as ‹!a && !b›.`, [
      r`Try $b$ true (Bob a knight). Then what Bob says is true, so $a \leftrightarrow b$ holds and $a$ is true too. Does Ann's statement $a \leftrightarrow \lnot b$ hold then?`,
      r`So Bob is a knave: $b$ is false. Then what he says is false, so $a \leftrightarrow b$ is false, and $a$ is not $b$.`,
    ], { hide: true });
    ex("sat(a ↔ (¬a ∧ ¬b))", r`Now Ann says "We are both knaves", and Bob says nothing. Write what she says as a formula, tie it to her as above, and find who is who.`, [
      r`What she says is $\lnot a \land \lnot b$, so her statement is $a \leftrightarrow (\lnot a \land \lnot b)$.`,
      r`Could Ann be a knight? Then "we are both knaves" would be true, and she would be a knave.`,
    ], { hide: true });
    md(r`
> [!summary]
> A connective is its truth table, and the table of $\to$ is forced: it is the only one that makes "every multiple of 4 is even" true. A formula is decided by its table: true in every row (a tautology), in some row (satisfiable, with a witness), or in none (a contradiction). One row is a counterexample, and one is enough.
`);
    md(r`This lesson went from a formula to its table. The next goes the other way: given any table at all, is there a formula that has it?`);
  });

  add("02-normal-forms.chalk", "Equivalence and normal forms", "A formula for any truth table, read off its rows; then the laws of logic as rewrites: negation normal form, CNF and DNF, one law a step.", ({ sec, md, m, ex }) => {
    sec("Equivalence and normal forms");
    md(r`
> [!goal]
> Write down a formula for any truth table, then reach the same normal forms from a formula by the laws of logic, one law a step.
`);
    md(r`Lesson 1 went from a formula to its table. Here is a table with no formula:`);
    md(r`
$$\begin{array}{ccc|c} p & q & r & \ ? \\ \hline T & T & T & F \\ T & T & F & T \\ T & F & T & T \\ T & F & F & F \\ F & T & T & F \\ F & T & F & F \\ F & F & T & F \\ F & F & F & T \end{array}$$
`);
    md(r`
> [!try]
> Find a formula with this table. Better: a method that works for any table.
`);
    sec("A formula for any table");
    md(r`Take one true row, $p, q, r = T, T, F$. The formula $p \land q \land \lnot r$ is true in that row and in no other: each literal pins down one variable. Write one such formula for each true row and join them with $\lor$. The result is true exactly when one of them is, which is exactly in the true rows:`);
    m("truthtable((p ∧ q ∧ ¬r) ∨ (p ∧ ¬q ∧ r) ∨ (¬p ∧ ¬q ∧ ¬r))");
    md(r`Nothing in that used this particular table. So every truth table has a formula, built from $\lnot$, $\land$ and $\lor$ alone (a table with no true row gets $\bot$).`);
    md(r`
> [!definition] Literal, term, clause, DNF, CNF
> A **literal** is a variable or its negation. A **term** is an $\land$ of literals and a **clause** an $\lor$ of them. A formula is in **disjunctive normal form** (DNF) when it is an $\lor$ of terms, as the one just built is, and in **conjunctive normal form** (CNF) when it is an $\land$ of clauses.
`);
    md(r`The same works upside down. A clause can be false in exactly one row: $\lnot p \lor \lnot q \lor \lnot r$ is false only at $T, T, T$. One such clause for each false row, joined with $\land$, rules out the false rows and nothing else: a CNF. So every formula is equivalent to one in DNF and to one in CNF.`);
    md(r`
> [!definition] Logical equivalence
> $\varphi \equiv \psi$ when $\varphi$ and $\psi$ have the same value under every assignment: the same truth table. Replacing a part of a formula by an equivalent one does not change the value of the whole.
`);
    sec("Without the table");
    md(r`Reading off rows costs a term per true row, and a formula in 20 variables has $2^{20} = 1048576$ rows. The laws of logic work on the formula instead. Each replaces a part by an equivalent part, and each is checked once and for all by a table of a few rows.`);
    md(r`
> [!theorem] The laws used below
> $p \to q \equiv \lnot p \lor q$, $\quad p \leftrightarrow q \equiv (p \to q) \land (q \to p)$, $\quad \lnot\lnot p \equiv p$,
>
> De Morgan: $\lnot(p \land q) \equiv \lnot p \lor \lnot q$ and $\lnot(p \lor q) \equiv \lnot p \land \lnot q$,
>
> distribution: $p \lor (q \land r) \equiv (p \lor q) \land (p \lor r)$ and $p \land (q \lor r) \equiv (p \land q) \lor (p \land r)$.
`);
    md(r`The first is lesson 1's table of $\to$ read as a formula: false only when $p$ is true and $q$ false. Each law is proved in Lean over the booleans, and the engine's normal forms are proved to keep the value of the formula (the dot next to each step).`);
    sec("Negation normal form");
    md(r`
> [!definition] Negation normal form (NNF)
> No $\to$ or $\leftrightarrow$, and $\lnot$ only directly on variables. Get there by eliminating the arrows, then pushing each negation inward with De Morgan's laws until it reaches a variable, cancelling double negations on the way.
`);
    md(r`Step through it: say which law comes next before you press ‹▸ Next step›.`);
    m("nnf(¬(p ∧ (q ∨ ¬r)))", { step: 0 });
    m("nnf(¬(p → q))", { work: true });
    md(r`
> [!mistake]
> The natural guess is that $\lnot$ just moves inside: $\lnot(p \land q) \equiv \lnot p \land \lnot q$. But "not both" is weaker than "neither". The engine finds the row where they differ:
`);
    m("equiv(¬(p ∧ q), ¬p ∧ ¬q)", { work: true });
    md(r`At $p$ true and $q$ false, "not both" holds and "neither" does not. De Morgan's law is the repair: the $\land$ turns into $\lor$, since "not both" means "at least one fails".`);
    sec("Conjunctive and disjunctive normal form");
    md(r`From NNF, distribute $\lor$ over $\land$ for CNF (or $\land$ over $\lor$ for DNF), as $a(b + c) = ab + ac$ in arithmetic, except that here each distributes over the other. A clause that contains both $p$ and $\lnot p$ is always true and drops out; so does a term with both, which is always false.`);
    m("cnf(p ∨ (q ∧ r))", { work: true });
    m("cnf(p ↔ q)", { step: 0 });
    m("dnf(p ↔ q)", { step: 0 });
    md(r`The DNF lists the two true rows of the table of $p \leftrightarrow q$, both false or both true, reached without the table.`);
    md(r`
> [!note] Why CNF, and its cost
> A CNF is a list of constraints that must all hold, each satisfied by any one of its literals. SAT solvers, which decide satisfiability for formulas with millions of variables, take their input in CNF. Distribution has a price, though: each further pair joined by $\lor$ doubles the clauses.
`);
    m("cnf((p ∧ q) ∨ (r ∧ s) ∨ (t ∧ u))");
    md(r`Three pairs give $2^3 = 8$ clauses, and $n$ pairs $2^n$. Solvers avoid that by naming subformulas with new variables (the Tseitin encoding), which keeps satisfiability rather than equivalence.`);
    sec("Exercises");
    md(r`Your answer must be in the form asked for and equivalent to the formula. Equivalence is decided by truth table, so a "not yet" is definite: the answer differs from the formula in some row.`);
    ex("nnf(¬(p ∨ ¬q))", r`Put $\lnot(p \lor \lnot q)$ in negation normal form.`, [
      r`De Morgan: $\lnot(a \lor b) \equiv \lnot a \land \lnot b$.`,
      r`Then $\lnot\lnot q \equiv q$.`,
    ]);
    ex("nnf(p → q)", r`Write $p \to q$ without $\to$: in negation normal form.`, [r`$p \to q$ fails only when $p$ is true and $q$ false.`]);
    ex("cnf((p ∧ q) ∨ r)", r`Put $(p \land q) \lor r$ in conjunctive normal form.`, [r`Distribute $\lor r$ over the $\land$: each conjunct gets its own $\lor r$.`]);
    ex("dnf(p ∧ (q ∨ r))", r`Put $p \land (q \lor r)$ in disjunctive normal form.`, [r`Distribute $p \land$ over the $\lor$.`]);
    ex("cnf(¬(p ∧ q) ∧ (p ∨ q))", r`Put $\lnot(p \land q) \land (p \lor q)$ in CNF. (It says "exactly one of $p$, $q$".)`, [
      r`Only the first part needs work: De Morgan.`,
    ]);
    ex("dnf((p ∧ q) ∨ (q ∧ r) ∨ (p ∧ r))", r`The **majority** of $p$, $q$, $r$ is true when at least two of them are. Write it in DNF, from its truth table or from the words.`, [
      r`Its true rows are $T, T, T$, then $T, T, F$, then $T, F, T$, then $F, T, T$: one term each.`,
      r`Or shorter: any two being true is enough, and a term need not mention the third variable.`,
    ], { hide: true });
    md(r`
> [!summary]
> Every truth table has a formula: the $\lor$ of its true rows (a DNF), or the $\land$ of clauses that rule out its false rows (a CNF). The laws of logic reach the same forms from a formula without its table: NNF pushes negations onto the variables, and distributing gives CNF or DNF.
`);
    md(r`
> [!note] Application: conditions in code
> The true rows of a table are also the branches of an ‹if›. [Simplifying conditions in code](#course=logic&lesson=2&app=1), an optional notebook beside this lesson, finds the smallest DNF of a condition and checks a rewrite of an ‹if› chain against the old one.
`);
    md(r`Tables and laws decide formulas about $p$ and $q$. Neither can check a statement about every number, which has infinitely many rows. The next lesson builds proofs instead, step by step, and has Lean check them.`);
  });

  app("02a-conditions-in-code.chalk", "Simplifying conditions in code", "The true rows of a condition are the branches of an if: the smallest DNF by Quine–McCluskey, branches that can never run, and a rewrite checked by truth table, in the engine and in Lean.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Simplifying conditions in code");
    md(r`
> [!goal]
> Read an ‹if› chain as a formula, find its smallest form, find the branches that can never run, and check that a rewrite changed the code's shape and not what it does.
`);
    md(r`An application of lesson 2, outside the course's order: nothing later depends on it. The last section uses Lean, which lesson 3 introduces.`);
    md(r`
‹‹‹ts
function canEdit(isAdmin: boolean, isOwner: boolean, locked: boolean): boolean {
  if (isAdmin) return true;
  else if (isOwner && !locked) return true;
  else if (isOwner && locked && isAdmin) return true;
  return false;
}
‹‹‹
`.replace(/‹‹‹/g, "```"));
    md(r`Name the conditions $a$ (‹isAdmin›), $o$ (‹isOwner›) and $l$ (‹locked›). A later branch runs only when the earlier ones failed, but every branch returns ‹true›, and $A \lor (\lnot A \land B) \equiv A \lor B$: so the function is true exactly when one of the branches' conditions is.`);
    m("truthtable(a ∨ (o ∧ ¬l) ∨ (o ∧ l ∧ a))");
    sec("The smallest DNF");
    md(r`Five true rows, so the DNF read off the table has five terms. ‹minimize› finds the *smallest* DNF with the same table, by the **Quine–McCluskey** method. It has one idea, used over and over, and then a choice at the end. Here it is by hand first.`);
    md(r`
**The true rows, a term each.** A row is a term that is true in that row only: $a$, $o$, $l$ true is $a \land o \land l$; $a$, $o$ true and $l$ false is $a \land o \land \lnot l$. The five true rows:

1. $a \land o \land l$
2. $a \land o \land \lnot l$
3. $a \land \lnot o \land l$
4. $a \land \lnot o \land \lnot l$
5. $\lnot a \land o \land \lnot l$
`);
    md(r`
> [!definition] Merging two terms
> Two terms **merge** when they have the same variables and differ in one of them only, plain in one and negated in the other: $a \land o \land l$ and $a \land o \land \lnot l$. Together they say "$a \land o$, and $l$ either way", which is $a \land o$:
> $$(x \land l) \lor (x \land \lnot l) = x \land (l \lor \lnot l) = x.$$
> So the pair can be replaced by the shorter term, without the variable they differ in.
`);
    md(r`
**Round 1** tries every pair of the five. Five pairs differ in one variable only:

- 1 and 2 differ only in $l$: they merge into $a \land o$.
- 1 and 3 differ only in $o$: $a \land l$.
- 2 and 4 differ only in $o$: $a \land \lnot l$.
- 2 and 5 differ only in $a$: $o \land \lnot l$.
- 3 and 4 differ only in $l$: $a \land \lnot o$.

The other pairs differ in two variables or more (1 and 4 differ in $o$ and in $l$) and do not merge. Every one of the five merged with something, and a term that merged is not needed any more: $a \land o \land l$ is true only where $a \land o$ is, so the shorter term says all it said. What is left is five shorter terms: $a \land o$, $a \land l$, $a \land \lnot l$, $o \land \lnot l$, $a \land \lnot o$.
`);
    md(r`
**Round 2** does the same with those five. Only terms with the same variables can merge, so $a \land o$ can merge with $a \land \lnot o$, and $a \land l$ with $a \land \lnot l$:

- $a \land o$ and $a \land \lnot o$ differ only in $o$: they merge into $a$.
- $a \land l$ and $a \land \lnot l$ differ only in $l$: they merge into $a$ too, the same term, kept once.
- $o \land \lnot l$ has nothing to merge with: $a \land \lnot l$ has the variable $a$, which it has not. It stays as it is.

**Round 3** has $a$ and $o \land \lnot l$, which do not merge. The method stops.
`);
    md(r`
> [!definition] Prime implicants
> The terms that merge no further, here $a$ and $o \land \lnot l$, are the **prime implicants**. Each is true only in true rows (it came from them), and none can lose a variable and stay so. Every smallest DNF is made of prime implicants.
`);
    md(r`
**The cover.** The DNF must still be true in each of the five true rows, so the last part picks prime implicants until every true row has one that is true in it. A prime implicant that is the *only* one true in some row is **essential**: no DNF can leave it out. Here both are essential:

- $a$ is the only one true in row 1, $a \land o \land l$ (there $l$ is true, so $o \land \lnot l$ is false);
- $o \land \lnot l$ is the only one true in row 5, $\lnot a \land o \land \lnot l$ (there $a$ is false).

So the smallest DNF is $a \lor (o \land \lnot l)$. When there are more prime implicants than needed, some are left out; the feature-flag exercise below has one that is.
`);
    md(r`The engine shows the same work. Each round's merges are steps under it, a pair each (click a step for its explanation in full), and the cover's terms are steps under it, each with the row it is kept for:`);
    m("minimize(a ∨ (o ∧ ¬l) ∨ (o ∧ l ∧ a))", { work: true });
    md(r`The third branch was **dead code**: whenever $o \land l \land a$ holds, $a$ already returned. The function is

‹‹‹ts
const canEdit = (isAdmin: boolean, isOwner: boolean, locked: boolean) => isAdmin || (isOwner && !locked);
‹‹‹

and ‹equiv› checks the rewrite against the original, every row of it:`.replace(/‹‹‹/g, "```"));
    m("equiv(a ∨ (o ∧ ¬l) ∨ (o ∧ l ∧ a), a ∨ (o ∧ ¬l))");
    md(r`A rewrite that goes one step too far is caught with the row that shows it:`);
    m("equiv(a ∨ (o ∧ ¬l) ∨ (o ∧ l ∧ a), a ∨ o)", { work: true });
    md(r`
> [!mistake]
> The smallest formula is not always the clearest code. Simplifying shows what the condition *is*; whether to write it that way is a question of what the next reader needs. The check is worth having either way: it says the two are the same, or exactly where they are not.
`);
    sec("Branches that never run");
    md(r`
‹‹‹ts
function shipping(express: boolean, member: boolean, heavy: boolean): string {
  if (express && !heavy) return "air";
  if (heavy) return "freight";
  if (member || !express) return "ground";
  return "standard";
}
‹‹‹
`.replace(/‹‹‹/g, "```"));
    md(r`Each ‹return› runs when its condition holds *and every earlier one failed*. With $e$, $m$, $h$ for the three flags, ‹"ground"› runs when $\lnot(e \land \lnot h) \land \lnot h \land (m \lor \lnot e)$. Its smallest form:`);
    m("minimize(¬(e ∧ ¬h) ∧ ¬h ∧ (m ∨ ¬e))", { work: true });
    md(r`$\lnot e \land \lnot h$: ‹member› does not matter at all. And ‹"standard"› runs when all three conditions fail. If that has no satisfying assignment, the line never runs:`);
    m("sat(¬(e ∧ ¬h) ∧ ¬h ∧ ¬(m ∨ ¬e))");
    sec("Conditions that depend on each other");
    md(r`So far each condition was a flag of its own: ‹isAdmin›, ‹isOwner› and ‹locked› can be true or false in any combination, so every row of the table can happen. Conditions in code are often about the same value, and then some rows cannot happen. ‹minimize› can use that, if it is told.`);
    md(r`
‹‹‹ts
function freeShipping(items: number, member: boolean): boolean {
  if (items > 5 && member) return true;               // a big order
  if (items > 3 && items <= 5 && member) return true; // a medium one
  return false;
}
‹‹‹
`.replace(/‹‹‹/g, "```"));
    md(r`Name the conditions: $\mathit{g5}$ for ‹items > 5›, $\mathit{g3}$ for ‹items > 3›, and $m$ for ‹member› (typed ‹g5›, ‹g3› and ‹m›). ‹items <= 5› is the opposite of ‹items > 5›, so it is $\lnot \mathit{g5}$. The function returns ‹true› when $(\mathit{g5} \land m) \lor (\mathit{g3} \land \lnot \mathit{g5} \land m)$. To the formula, $\mathit{g5}$ and $\mathit{g3}$ are two unrelated variables, so it has all 8 rows, and the smallest DNF over all 8 still has two terms:`);
    m("minimize((g5 ∧ m) ∨ (g3 ∧ ¬g5 ∧ m))");
    md(r`But a number above 5 is above 3. A row where $\mathit{g5}$ is true and $\mathit{g3}$ false, ‹items > 5› but not ‹items > 3›, is a row of the table that no value of ‹items› reaches.`);
    md(r`
> [!definition] Don't-cares
> A row that cannot happen is a **don't-care**: the code never meets it, so a simpler condition may be true or false there, whichever makes it smaller. ‹minimize(φ, d)› takes a second formula $d$, true exactly in the rows that cannot happen. Here $d$ is $\mathit{g5} \land \lnot \mathit{g3}$.
`);
    m("minimize((g5 ∧ m) ∨ (g3 ∧ ¬g5 ∧ m), g5 ∧ ¬g3)", { work: true });
    md(r`The don't-care rows join the true rows as terms, so they can merge; one of them, $\mathit{g5} \land \lnot \mathit{g3} \land m$, lets $\mathit{g3} \land m$ cover what $\mathit{g5} \land m$ covered, and $\mathit{g5} \land m$ is not needed. Read back, the two branches were one:

‹‹‹ts
const freeShipping = (items: number, member: boolean) => items > 3 && member;
‹‹‹

This rewrite is right only because of what the don't-care says, which the formula alone does not know. ‹equiv› compares all 8 rows, and finds the two differ in the row that cannot happen:`.replace(/‹‹‹/g, "```"));
    m("equiv((g5 ∧ m) ∨ (g3 ∧ ¬g5 ∧ m), g3 ∧ m)", { work: true });
    md(r`On the rows that can happen, those where $d$ is false, they agree:`);
    m("taut(¬(g5 ∧ ¬g3) → (((g5 ∧ m) ∨ (g3 ∧ ¬g5 ∧ m)) ↔ (g3 ∧ m)))");
    sec("Exercises");
    md(r`Answer with a formula, typing ‹&&›, ‹||› and ‹!› or the glyphs. For ‹minimize›, the answer must be a DNF with the same truth table and no bigger than the smallest; ↻ Another one gives another.`);
    ex("minimize((b ∧ ¬t) ∨ (b ∧ t ∧ s) ∨ (¬b ∧ s ∧ t))", r`A feature is on when ‹(beta && !trial) || (beta && trial && signedIn) || (!beta && signedIn && trial)›. With $b$, $t$, $s$, find the smallest DNF.`, [
      r`Two of the terms share $t \land s$ and differ only in $b$.`,
      r`$b \land \lnot t$ is the only term true when $b$ holds and $t$ does not.`,
    ], { hide: true });
    ex("equiv((p ∧ ¬q) ∨ (p ∧ q) ∨ (¬p ∧ q), p ∨ q)", r`Someone rewrote ‹(p && !q) || (p && q) || (!p && q)› as ‹p || q›. Is the rewrite right? Answer true or false.`, [
      r`The three terms are three of the four rows. Which row is missing, and what does ‹p || q› say there?`,
    ]);
    ex("sat(¬(a ∧ b) ∧ ¬a ∧ ¬(¬b))", r`In ‹if (a && b) return 1; if (a) return 2; if (!b) return 3; return 4;› can ‹return 4› run? Give an assignment that reaches it, or ‹false› if none does.`, [
      r`It runs when all three conditions fail: $\lnot(a \land b) \land \lnot a \land \lnot\lnot b$.`,
      r`$\lnot a$ and $b$: then $a \land b$ fails too.`,
    ], { hide: true });
    sec("Checking it in Lean");
    md(r`With the conditions as ‹Bool›s, a function is a truth table Lean can run, and ‹decide› checks a statement about every row by running it. Lesson 3 introduces Lean; here it needs only one tactic.`);
    lean(r`def canEdit (isAdmin isOwner locked : Bool) : Bool :=
  if isAdmin then true
  else if isOwner && !locked then true
  else if isOwner && locked && isAdmin then true
  else false

def canEdit' (isAdmin isOwner locked : Bool) : Bool :=
  isAdmin || (isOwner && !locked)`);
    lx(r`theorem canEdit_simpler : ∀ a o l, canEdit a o l = canEdit' a o l := by`, r`Prove that the rewrite does what the original does, for every input.`, r`  decide`, [
      r`Three ‹Bool›s are 8 rows: ‹decide› evaluates both sides in each.`,
    ]);
    md(r`A wrong rewrite does not get a proof. ‹decide› says the statement is false instead:

‹‹‹
theorem wrong : ∀ a o l, canEdit a o l = (a || o) := by decide
-- error: Tactic decide proved that the proposition
--   ∀ (a o l : Bool), canEdit a o l = (a || o)
-- is false
‹‹‹`.replace(/‹‹‹/g, "```"));
    lean(r`inductive Ship where
  | air | freight | ground | standard
  deriving DecidableEq, Repr

def shipping (express member heavy : Bool) : Ship :=
  if express && !heavy then .air
  else if heavy then .freight
  else if member || !express then .ground
  else .standard`);
    lx(r`theorem shipping_never_standard : ∀ e m h, shipping e m h ≠ .standard := by`, r`Prove that ‹shipping› never answers ‹standard›: the last branch is dead.`, r`  decide`, [
      r`The same tactic: a statement about finitely many inputs, each checked.`,
    ]);
    lx(r`theorem shipping_ignores_member : ∀ e m h, shipping e m h = shipping e false h := by`, r`Prove that ‹member› makes no difference.`, r`  decide`, [
      r`Compare each input with the same one where ‹member› is ‹false›.`,
    ]);
    md(r`Lean goes further for a ‹match›: an arm that can never be reached is an error, not a warning.

‹‹‹
def route (admin owner : Bool) : String :=
  match admin, owner with
  | true, _      => "full"
  | false, true  => "own"
  | false, false => "none"
  | true, true   => "never"
-- error: Redundant alternative: Any expression matching
--   true, true
-- will match one of the preceding alternatives
‹‹‹`.replace(/‹‹‹/g, "```"));
    md(r`
> [!summary]
> An ‹if› chain whose branches return the same thing is the $\lor$ of their conditions; a later branch also has the earlier ones fail. ‹minimize› finds the smallest DNF (with don't-cares for rows that cannot happen), ‹sat› finds whether a branch can run at all, and ‹equiv› checks a rewrite, naming the row where it goes wrong. In Lean, ‹decide› proves the same things about ‹Bool› functions by running them on every input.
`);
  });

  add("03-natural-deduction.chalk", "Proofs as Lean tactics", "Natural deduction in Lean: what it takes to prove each connective and what you can do with one, and proofs as programs.", ({ sec, md, m, lean, lx }) => {
    sec("Proofs as Lean tactics");
    md(r`
> [!goal]
> Prove propositional statements in Lean by asking, for each connective, what it takes to prove one and what you can do with one.
`);
    md(r`
> [!note] New to Lean?
> This lesson starts using Lean. If you have never written any, [Lean from zero](#course=lean) teaches what these lessons assume, from ‹#eval› to proofs by induction and finding the theorems a proof needs, in seven short lessons.
`);
    md(r`A truth table checks a formula by trying every row. That stops working for "every natural number $n$ satisfies $n + 0 = n$": the rows never end. A **proof** derives a statement by rules instead, each a small step that is obviously valid, and Lean checks every step. What should the rules be?`);
    sec("What each connective needs");
    md(r`
> [!try]
> To convince someone of $p \land q$, what must you hand them? If someone hands you a proof of $p \land q$, what can you get out of it? Ask the same of $p \lor q$ and of $p \to q$ before reading on.
`);
    md(r`
- $p \land q$: hand over a proof of each, a pair. Given one, you can take either half.
- $p \lor q$: hand over a proof of one of them, saying which. Given one, you do not know which side holds, so you prove what you are after twice: once assuming $p$, once assuming $q$.
- $p \to q$: hand over a method that turns any proof of $p$ into a proof of $q$; to build it, assume $p$ and derive $q$. Given one and a proof of $p$, apply it and get $q$.
- $\lnot p$ is $p \to \bot$: a method that turns any proof of $p$ into a contradiction.
`);
    md(r`
> [!definition] Introduction and elimination
> Natural deduction is these answers written as rules: for each connective, how to **introduce** it (prove it) and how to **eliminate** it (use it). In Lean, ‹intro› assumes the premise of $\to$, and applying ‹h hp› uses one; ‹constructor› or ‹⟨hp, hq⟩› builds $\land$, and ‹h.1›, ‹h.2› take it apart; ‹left› and ‹right› build $\lor$, and ‹cases› uses it.
`);
    md(r`
> [!note] Typing the symbols
> In a Lean cell, type a backslash and a name, and it turns into the symbol as you keep typing: ‹\and› gives ‹∧›, ‹\or› gives ‹∨›, ‹\not› gives ‹¬›, ‹\to› gives ‹→›, ‹\<› and ‹\>› give ‹⟨› and ‹⟩›, and ‹\.› gives the ‹·› that starts each case below. For any other symbol, hover over it in a Lean cell: Lean shows how to type it.
`);
    lean(r`example (p q : Prop) (hp : p) (hq : q) : p ∧ q := by
  constructor
  · exact hp
  · exact hq

example (p q : Prop) : p ∧ q → q := by
  intro h
  exact h.2

example (p q : Prop) : p → p ∨ q := by
  intro hp
  left
  exact hp

example (p : Prop) : p ∨ p → p := by
  intro h
  cases h with
  | inl hp => exact hp
  | inr hp => exact hp`);
    md(r`Put the cursor after a tactic, and the Lean goals panel below the notebook shows what is left to do: first the hypotheses you have, one per line (‹hp : p› is a proof of $p$ named ‹hp›), then, after ‹⊢›, the statement still to prove.`);
    md(r`‹cases h with› splits a proof of $p \lor q$ into its two cases, ‹inl› (the left side, $p$) and ‹inr› (the right side, $q$), and names the proof each case holds; in the last example both are ‹hp›. Without ‹with› the cases still come, but their proofs are unnamed (the goals panel shows ‹h✝›), so you cannot refer to them.`);
    sec("Exercises");
    md(r`Replace ‹sorry› with a proof. Lean checks it as you type; the exercise is done when Lean accepts it with nothing left unproved.`);
    lx(r`theorem and_swap' (p q : Prop) : p ∧ q → q ∧ p := by`, r`Prove that $\land$ commutes.`, r`  intro ⟨hp, hq⟩
  exact ⟨hq, hp⟩`, [r`‹intro ⟨hp, hq⟩› takes the conjunction apart as it introduces it.`, r`‹exact ⟨hq, hp⟩› builds the conjunction the other way round.`]);
    lx(r`theorem or_swap' (p q : Prop) : p ∨ q → q ∨ p := by`, r`Prove that $\lor$ commutes.`, r`  intro h
  cases h with
  | inl hp => exact Or.inr hp
  | inr hq => exact Or.inl hq`, [r`After ‹intro h›, write ‹cases h with›, then one line per case: ‹| inl hp => …›, where ‹hp : p›, and ‹| inr hq => …›, where ‹hq : q›.`, r`‹Or.inr hp› proves ‹q ∨ p› from ‹hp : p›.`]);
    lx(r`theorem modus_tollens (p q : Prop) : (p → q) → ¬q → ¬p := by`, r`Prove *modus tollens*: if $p$ implies $q$ and $q$ is false, then $p$ is false.`, r`  intro hpq hnq hp
  exact hnq (hpq hp)`, [r`‹¬p› is ‹p → False›, so ‹intro› can take a proof of ‹p› too.`, r`Applying the ‹p → q› hypothesis to the proof of ‹p› gives a proof of ‹q›, and the ‹¬q› hypothesis turns that into ‹False›.`]);
    lx(r`theorem curry' (p q r : Prop) : (p ∧ q → r) → (p → q → r) := by`, r`Prove that a function of a pair can take its arguments one at a time.`, r`  intro h hp hq
  exact h ⟨hp, hq⟩`, [r`Introduce all three hypotheses (the ‹p ∧ q → r› function, then proofs of ‹p› and of ‹q›), then apply the function to the pair of the two proofs.`]);
    lx(r`theorem not_or_split (p q : Prop) : ¬(p ∨ q) → ¬p ∧ ¬q := by`, r`Prove one of De Morgan's laws: if neither $p \lor q$, then not $p$ and not $q$.`, r`  intro h
  exact ⟨fun hp => h (Or.inl hp), fun hq => h (Or.inr hq)⟩`, [r`A proof of ‹¬p› is a function from ‹p› to ‹False›.`, r`Given ‹hp : p›, ‹Or.inl hp› proves ‹p ∨ q›, which the ‹¬(p ∨ q)› hypothesis refutes.`]);
    sec("Proofs are programs");
    md(r`
> [!note] Curry–Howard
> "A method that turns any proof of $p$ into a proof of $q$" is a function, and in Lean it is one: the term ‹fun hp => h (Or.inl hp)› from the last exercise takes a proof of $p$ to a proof of $\bot$. A proof of $p \land q$ is a pair. Propositions are types and proofs are their values; checking a proof is type checking. The λ-calculus courses come back to this.
`);
    lean(r`example (p q : Prop) : p ∧ q → q ∧ p := fun ⟨hp, hq⟩ => ⟨hq, hp⟩`);
    md(r`
> [!mistake]
> It is natural to expect every tautology to have a proof by these rules. $\lnot\lnot p \to p$ is a tautology:
`);
    m("taut(¬¬p → p)");
    md(r`Yet the rules above give no proof of it. Try: after ‹intro h›, the goal is ‹p›, and all you have is ‹h : ¬¬p›, which is ‹¬p → False›. To use ‹h› you must first hand it a ‹¬p›, a way to turn any proof of $p$ into ‹False›, and nothing gives you one. No other rule produces a ‹p› out of nothing either. ‹h› says that $p$ cannot be refuted, and that is not a proof of $p$: there is no evidence for $p$ in it to hand over.`);
    md(r`A truth table takes for granted that every proposition is true or false. Classical logic adds that as a rule of its own, in either of two forms (each proves the other):

- **excluded middle**, ‹Classical.em p : p ∨ ¬p›: $p$ holds or it does not, without saying which. ‹cases› on it: in the ‹p› case you are done, and in the ‹¬p› case ‹h› turns it into ‹False›, from which anything follows (‹absurd hnp h› proves any goal from ‹hnp : ¬p› and ‹h : ¬¬p›).
- **proof by contradiction**, ‹Classical.byContradiction : (¬p → False) → p›: to prove $p$, assume ‹¬p› and derive ‹False›. Its premise is ‹¬¬p› spelled out, so it is $\lnot\lnot p \to p$ itself.`);
    lean(r`theorem dne (p : Prop) : ¬¬p → p := by
  intro h
  exact Classical.byContradiction h

example (p : Prop) : ¬¬p → p := by
  intro h
  cases Classical.em p with
  | inl hp => exact hp
  | inr hnp => exact absurd hnp h`);
    md(r`
> [!summary]
> Each connective's rules say what it takes to prove it and what you can do with it, and Lean's tactics are those rules. A proof of an implication is a function; a proof of a conjunction is a pair. Excluded middle is the one extra principle classical logic adds.
`);
    sec("Going further: De Morgan without excluded middle");
    md(r`
> [!note] Optional
> This section goes past the lesson: where the rules above stop, and what excluded middle adds. Its exercises are optional and do not count toward the lesson's progress.
`);
    md(r`De Morgan's laws are two equivalences, so four implications. Classically all four hold, and the truth tables agree:`);
    m("equiv(¬(p ∨ q), ¬p ∧ ¬q)");
    m("equiv(¬(p ∧ q), ¬p ∨ ¬q)");
    md(r`
1. $\lnot(p \lor q) \to \lnot p \land \lnot q$, which you proved above (‹not_or_split›);
2. $\lnot p \land \lnot q \to \lnot(p \lor q)$;
3. $\lnot p \lor \lnot q \to \lnot(p \land q)$;
4. $\lnot(p \land q) \to \lnot p \lor \lnot q$.
`);
    md(r`
> [!try]
> The rules of this lesson prove three of the four. Before reading on, find the odd one out: in which of them must you *build* an $\lor$, and from what?
`);
    lx(r`theorem not_or_of_both (p q : Prop) : ¬p ∧ ¬q → ¬(p ∨ q) := by`, r`Prove law 2: if not $p$ and not $q$, then not $p \lor q$.`, r`  intro ⟨hnp, hnq⟩ h
  cases h with
  | inl hp => exact hnp hp
  | inr hq => exact hnq hq`, [
      r`‹¬(p ∨ q)› is ‹p ∨ q → False›: after the pair, introduce a proof of ‹p ∨ q› too.`,
      r`‹cases› on it, naming each side (‹with | inl hp => … | inr hq => …›): in each case one half of the pair refutes what you have.`,
    ], { optional: true });
    lx(r`theorem not_and_of_either (p q : Prop) : ¬p ∨ ¬q → ¬(p ∧ q) := by`, r`Prove law 3: if not $p$ or not $q$, then not both.`, r`  intro h ⟨hp, hq⟩
  cases h with
  | inl hnp => exact hnp hp
  | inr hnq => exact hnq hq`, [
      r`Introduce the ‹∨› and the pair, then ‹cases … with› on the ‹∨›, naming each side.`,
      r`Whichever side you get refutes one half of the pair.`,
    ], { optional: true });
    sec("Why the fourth needs more");
    md(r`In 1, 2 and 3 you take apart what you are given and build a pair or a function. In 4 you must build $\lnot p \lor \lnot q$, and a proof of an $\lor$ says which side holds: ‹left› or ‹right›, chosen by you. All you have is $h : \lnot(p \land q)$, a function that turns a proof of $p \land q$ into a contradiction, and you can only use it once you have both $p$ and $q$. Every attempt stalls at that point. Here is one, with ‹sorry›, Lean's placeholder for a missing proof, where it stalls (the first line only stops Lean warning about the ‹sorry›):`);
    lean(r`set_option warn.sorry false in
example (p q : Prop) : ¬(p ∧ q) → ¬p ∨ ¬q := by
  intro h
  left           -- commit: it is p that fails
  intro hp       -- now prove False from h : ¬(p ∧ q) and hp : p
  exact h ⟨hp, sorry⟩  -- h needs a proof of q as well, and nothing gives one`);
    md(r`Put the cursor on ‹sorry› to see the goal there: ‹q›, and nothing above ‹⊢› proves it, since neither hypothesis says anything about $q$ on its own. Try ‹right› instead of ‹left›: it stalls the same way, now for want of a proof of $p$.`);
    md(r`But $\lor$ allows both sides to hold, so why is choosing a side a problem? Because the proof must work for every $p$ and $q$ at once, without knowing which row of the truth table it is in, and the side that holds changes from row to row:

- $p$ true, $q$ false: only $\lnot q$ holds, so only ‹right› can work;
- $p$ false, $q$ true: only $\lnot p$ holds, so only ‹left› can work;
- both false: both hold, and either works;
- both true: $\lnot(p \land q)$ is false, so there is nothing to prove.

A truth table checks each row on its own. A proof writes ‹left› or ‹right› once, for every row, and no single choice is right in all of them; to choose row by row it would have to find out which row it is in, and that means deciding $p$.`);
    md(r`No cleverer proof exists either. Take for $p$ a statement nobody has settled, Goldbach's conjecture $G$, and for $q$ its negation $\lnot G$. Then $\lnot(G \land \lnot G)$ has a one-line proof, ‹fun ⟨g, ng⟩ => ng g›, and law 4 would turn it into $\lnot G \lor \lnot\lnot G$: a proof that says which side, so a proof that settles whether Goldbach's conjecture can be refuted, for free. The rules of this lesson never decide anything for free; that is what makes them **constructive**.`);
    md(r`What they can prove is weaker: you cannot say *which* of $p$ and $q$ fails, but you can show that *neither* failing is impossible. That is the double negation of law 4, and it needs no excluded middle.`);
    lx(r`theorem not_not_either (p q : Prop) : ¬(p ∧ q) → ¬¬(¬p ∨ ¬q) := by`, r`Prove that law 4's conclusion cannot be refuted: from $\lnot(p \land q)$, derive $\lnot\lnot(\lnot p \lor \lnot q)$.`, r`  intro h k
  apply k
  left
  intro hp
  apply k
  right
  intro hq
  exact h ⟨hp, hq⟩`, [
      r`After ‹intro h k›, ‹k : ¬(¬p ∨ ¬q)› refutes whichever side you give it, and you may use it more than once.`,
      r`Give it ‹¬p›: to prove that, assume ‹hp : p›. Now use ‹k› again, with ‹¬q›.`,
      r`With proofs of both ‹p› and ‹q› in hand, apply the ‹¬(p ∧ q)› hypothesis to the pair of them.`,
    ], { optional: true });
    md(r`The trick is that ‹k› can be used twice. Hypotheses in Lean are never used up: ‹apply k› turns the goal ‹False› into ‹k›'s premise, ‹¬p ∨ ¬q›, and ‹k› stays among the hypotheses, ready to apply again. A proof of an implication is a function, and a function can be called as often as you like. (There are logics in which each hypothesis is used exactly once, linear logic among them, but Lean's is not one.)`);
    md(r`So the first time you claim $\lnot p$; inside that claim you have $p$, so you take it back and claim $\lnot q$ instead; now you hold $p$ and $q$ together, and $h$ refutes them. A classical proof of law 4 decides which side; this one only shows that refusing both sides is contradictory.`);
    lx(r`theorem not_and_split (p q : Prop) : ¬(p ∧ q) → ¬p ∨ ¬q := by`, r`Now prove law 4 itself, with excluded middle: ‹Classical.em p : p ∨ ¬p›.`, r`  intro h
  cases Classical.em p with
  | inl hp => exact Or.inr (fun hq => h ⟨hp, hq⟩)
  | inr hnp => exact Or.inl hnp`, [
      r`‹cases Classical.em p with› gives two cases: ‹| inl hp => …›, where ‹hp : p›, and ‹| inr hnp => …›, where ‹hnp : ¬p›.`,
      r`If ‹¬p›, that is the left side. If ‹p›, then a proof of ‹q› would contradict the ‹¬(p ∧ q)› hypothesis: the right side.`,
    ], { optional: true });
    sec("Where excluded middle comes from: choice");
    md(r`In Lean, excluded middle is not an axiom. ‹Classical.em› is a theorem, proved from the **axiom of choice**, ‹Classical.choice : Nonempty α → α›: given only a proof that a type has an element, it hands you an element. A proof that something exists need not say which, and choice produces one anyway, with no recipe for finding it. That is exactly what a constructive proof cannot do, and it is enough to decide every proposition (Diaconescu's theorem).`);
    md(r`
> [!theorem] Diaconescu's argument
> Let $p$ be any proposition: the one to decide. We prove $p \lor \lnot p$ from choice.
>
> Define two properties of a boolean $x$:
> - $U(x)$: "$x = \mathsf{true}$, or $p$";
> - $V(x)$: "$x = \mathsf{false}$, or $p$".
>
> Each property holds of some boolean, whatever $p$ is: $U(\mathsf{true})$ and $V(\mathsf{false})$. From these two proofs of existence, choice produces two booleans: $u$, one with $U(u)$, and $v$, one with $V(v)$. (In Lean below they are ‹Classical.choose hU› and ‹Classical.choose hV›.) Nobody can compute $u$ or $v$, but they are booleans, and whether two booleans are equal can always be decided, with no excluded middle. So either $u \neq v$ or $u = v$:
> - **If $u \neq v$, then $p$ is false.** Suppose $p$ held. Then $U(x)$ and $V(x)$ are both true of every $x$, so $U$ and $V$ are the same property; choice, given the same property, gives the same boolean, so $u = v$. That contradicts $u \neq v$.
> - **If $u = v$, then $p$ is true.** $U(u)$ says $u = \mathsf{true}$ or $p$, and $V(v)$ says $v = \mathsf{false}$ or $p$. If neither one gave $p$, then $u = \mathsf{true}$ and $v = \mathsf{false}$, so $u \neq v$. So one of them gave $p$.
`);
    md(r`Choice picked $u$ and $v$ without saying how, and whether they came out equal records whether $p$ holds. Two smaller axioms make "the same property" literal: **propositional extensionality** (‹propext›: equivalent propositions are equal) and **function extensionality** (from ‹Quot.sound›: functions that agree everywhere are equal). In Lean:`);
    lean(r`theorem em_by_choice (p : Prop) : p ∨ ¬p := by
  let U : Bool → Prop := fun x => x = true ∨ p
  let V : Bool → Prop := fun x => x = false ∨ p
  have hU : ∃ x, U x := ⟨true, Or.inl rfl⟩
  have hV : ∃ x, V x := ⟨false, Or.inl rfl⟩
  have hu : U (Classical.choose hU) := Classical.choose_spec hU
  have hv : V (Classical.choose hV) := Classical.choose_spec hV
  -- the two picks are booleans, and booleans can be compared
  have differ_or_p : Classical.choose hU ≠ Classical.choose hV ∨ p := by
    cases hu with
    | inr h => exact Or.inr h
    | inl hu =>
      cases hv with
      | inr h => exact Or.inr h
      | inl hv => exact Or.inl (by rw [hu, hv]; decide)
  -- if p holds, U and V are the same property, and choice picks the same from the same
  have same_if_p : p → Classical.choose hU = Classical.choose hV := by
    intro hp
    have hUV : U = V := funext fun x => propext ⟨fun _ => Or.inr hp, fun _ => Or.inr hp⟩
    have : ∀ (eU : ∃ x, U x) (eV : ∃ x, V x), Classical.choose eU = Classical.choose eV := by
      rw [hUV]; intro _ _; rfl
    exact this hU hV
  cases differ_or_p with
  | inl hne => exact Or.inr (fun hp => hne (same_if_p hp))
  | inr hp => exact Or.inl hp`);
    md(r`‹#print axioms› lists what a proof rests on. The proofs that took things apart and built pairs and functions rest on nothing; anything through excluded middle rests on choice. (An exercise you have not finished shows ‹sorryAx›, Lean's placeholder for the missing proof.)`);
    lean(r`#print axioms not_or_split
#print axioms not_and_of_either
#print axioms not_not_either
#print axioms not_and_split
#print axioms em_by_choice`);
    md(r`
> [!summary]
> Constructively, a proof of $p \lor q$ says which side holds. Three of De Morgan's four implications never need to decide one; the fourth does, and gets it from excluded middle, which Lean derives from the axiom of choice. Choice is why classical proofs can exist without saying how to compute what they promise, and Lean marks a definition that uses it ‹noncomputable›: there is nothing to run.
`);
    md(r`So far every statement was about $p$ and $q$. Most statements in mathematics are about every number, or some number. The next lesson adds $\forall$ and $\exists$.`);
  });

  add("04-quantifiers.chalk", "Predicates and quantifiers", "∀ as a long ∧ and ∃ as a long ∨: counterexamples and witnesses, negation by De Morgan, the order of quantifiers, and quantifiers in Lean.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Predicates and quantifiers");
    md(r`
> [!goal]
> Read $\forall$ as a long $\land$ and $\exists$ as a long $\lor$; find the counterexample or the witness; negate them; prove simple ones in Lean.
`);
    md(r`"Every multiple of 4 is even", "some prime is even": statements like these are about a whole set of things at once. Over a small set they are formulas you already know. "For every $n$ in $\{1, 2, 3\}$, $n^2 \ge 2n$" says three things joined by $\land$:`);
    m("∀ n ∈ {1, 2, 3}, n^2 ≥ 2n", { work: true });
    m("(1^2 ≥ 2*1) ∧ (2^2 ≥ 2*2) ∧ (3^2 ≥ 2*3)");
    md(r`
> [!definition] Quantifiers
> $\forall n \in S,\ \varphi(n)$ says $\varphi$ holds for every $n$ in $S$: over $S = \{1, 2, 3\}$ it is $\varphi(1) \land \varphi(2) \land \varphi(3)$. $\exists n \in S,\ \varphi(n)$ says it holds for at least one: $\varphi(1) \lor \varphi(2) \lor \varphi(3)$. So a $\forall$ is refuted by one false case, a **counterexample**, and an $\exists$ is proved by one true case, a **witness**.
`);
    md(r`Over a finite set the engine checks every element in order, and names the one that decided. Type ‹forall n in 1..10, …› or the glyphs; the body can compare numbers and use ‹prime›, ‹even›, ‹odd› and ‹∣› (divides).`);
    m("∀ n ∈ 1..10, n^2 ≥ n", { work: true });
    m("∀ n ∈ 1..10, n^2 ≥ 2n", { work: true });
    m("∃ n ∈ {4, 6, 9, 11}, prime(n)", { work: true });
    sec("Negation");
    md(r`
> [!try]
> What is "not every $n$ has $\varphi(n)$", written without a $\lnot$ in front? Write it as $\lnot(\varphi(1) \land \varphi(2) \land \varphi(3))$ and use De Morgan from lesson 2.
`);
    md(r`
> [!theorem] Negating a quantifier
> $\lnot \forall n,\ \varphi(n) \equiv \exists n,\ \lnot\varphi(n)$ and $\lnot \exists n,\ \varphi(n) \equiv \forall n,\ \lnot\varphi(n)$: "not every" is "some not", and "none" is "every not". It is De Morgan's law for a long $\land$ or $\lor$.
`);
    m("¬(∀ n ∈ 1..10, n^2 ≥ 2n)");
    m("∃ n ∈ 1..10, ¬(n^2 ≥ 2n)", { work: true });
    md(r`The witness of the second is the counterexample of the first: $n = 1$.`);
    sec("The order of quantifiers");
    md(r`
> [!mistake]
> Swapping two quantifiers looks harmless and is not. "Every $n$ has some $m$ different from it" is true; "some $m$ is different from every $n$" is false, since that $m$ would have to differ from itself.
`);
    m("∀ n ∈ 1..6, ∃ m ∈ 1..6, m ≠ n");
    m("∃ m ∈ 1..6, ∀ n ∈ 1..6, m ≠ n");
    md(r`Read them as a game. In $\forall n\, \exists m$ your opponent picks $n$ first and you answer with an $m$ that may depend on it. In $\exists m\, \forall n$ you must commit to one $m$ before seeing any $n$, which is harder.`);
    sec("Checking is not proving");
    md(r`
> [!mistake]
> A statement about every natural number is not proved by checking some of them. Euler noticed that $n^2 + n + 41$ is prime for $n = 1, 2, 3, \dots$, a long way:
`);
    m("∀ n ∈ 1..39, prime(n^2 + n + 41)");
    m("∀ n ∈ 1..40, prime(n^2 + n + 41)", { work: true });
    md(r`At $n = 40$ it is $40^2 + 40 + 41 = 41^2$. Thirty-nine checks passed and the fortieth failed. Checking finds counterexamples; only a proof covers every $n$.`);
    sec("Exercises");
    md(r`Answer ‹true› or ‹false›.`);
    ex("∀ n ∈ 1..20, prime(n) → odd(n)", r`Is every prime between 1 and 20 odd?`, [r`One prime is even.`]);
    ex("∃ n ∈ 3..30, n^2 = 2^n", r`Is there an $n$ between 3 and 30 with $n^2 = 2^n$?`, [r`Try small powers of 2.`]);
    ex("∀ n ∈ 1..12, 3 ∣ n^3 - n", r`Does 3 divide $n^3 - n$ for every $n$ from 1 to 12?`, [r`Factor it: $n^3 - n = (n-1)\,n\,(n+1)$. What is true of three consecutive numbers?`]);
    ex("∀ n ∈ 1..10, n^2 ≤ 2^n", r`Is $n^2 \le 2^n$ for every $n$ from 1 to 10?`, [r`Compute both sides for $n = 3$.`]);
    ex("∀ n ∈ 1..10, ∃ m ∈ 1..10, m > n", r`Play the game: for every $n$ from 1 to 10, is there an $m$ from 1 to 10 with $m > n$?`, [r`Which $n$ has no answer inside $1..10$? Over all natural numbers the answer would change.`]);
    sec("Quantifiers in Lean");
    md(r`Over all natural numbers there is no finite $\land$ to check, so Lean asks for proofs, built the way lesson 3's were. A proof of $\exists n, P(n)$ is a pair: the witness and a proof that it works. A proof of $\forall n, P(n)$ is a function taking any $n$ to a proof of $P(n)$.`);
    lean(r`example : ∃ n : Nat, n * n = 16 := ⟨4, rfl⟩

example : ∀ n : Nat, n + 0 = n := fun _ => rfl`);
    lx(r`theorem exists_sq_36 : ∃ n : Nat, n * n = 36 := by`, r`Give a witness.`, r`  exact ⟨6, rfl⟩`, [r`‹exact ⟨w, rfl⟩›, with the right ‹w›.`]);
    lx(r`theorem forall_and_left (α : Type) (P Q : α → Prop) : (∀ x, P x ∧ Q x) → ∀ x, P x := by`, r`If every $x$ has both properties, every $x$ has the first.`, r`  intro h x
  exact (h x).1`, [r`‹intro h x›, then ‹h x› is a proof of ‹P x ∧ Q x›.`]);
    lx(r`theorem not_exists_forall (α : Type) (P : α → Prop) : (¬ ∃ x, P x) → ∀ x, ¬ P x := by`, r`Prove one half of negating $\exists$: if no $x$ has $P$, every $x$ lacks it.`, r`  intro h x hx
  exact h ⟨x, hx⟩`, [r`‹¬ P x› is ‹P x → False›: introduce the proof ‹hx› too.`, r`Then ‹⟨x, hx⟩› proves the ‹∃› that ‹h› denies.`]);
    md(r`
> [!summary]
> $\forall$ is a long $\land$ and $\exists$ a long $\lor$: one counterexample refutes a $\forall$, one witness proves an $\exists$, and negation swaps them by De Morgan's law. Their order changes the meaning. Over a finite set both can be checked; over all numbers they must be proved.
`);
    md(r`
> [!note] Application: “for every” in SQL
> A database query has no word for "every", only ‹EXISTS› and ‹NOT›. [“For every” in SQL](#course=logic&lesson=4&app=1), an optional notebook beside this lesson, builds it with this lesson's law for negating a quantifier, and tests a query that asks the wrong question.
`);
    md(r`Euler's polynomial passed 39 checks and still failed. How can a finite argument cover every natural number? The next lesson's answer is induction.`);
  });

  app("04a-sql-for-all.chalk", "“For every” in SQL", "SQL can say “there exists” and not “for every”: the double NOT EXISTS that De Morgan's law gives, checked on a small shop's tables, the query that answers another question, and the empty table.", ({ sec, md, m, ex, lean, lx }) => {
    const O = "{11, 12, 13, 21, 23, 32}", P = "{1, 2, 3}", C = "{1, 2, 3}";
    sec("“For every” in SQL");
    md(r`
> [!goal]
> Write "for every" in a language that only has "there exists", check on a small table that the two say the same, and catch the query that answers a different question.
`);
    md(r`An application of lesson 4, outside the course's order: nothing later depends on it. It uses the lesson's quantifiers and the law for negating them, and only as much SQL as it shows. The last section uses Lean, as lesson 4 does.`);
    md(r`A shop keeps three tables:

- **customers**: 1 Ada, 2 Bo, 3 Cy;
- **products**: 1 pen, 2 ink, 3 pad;
- **orders**, a row for each purchase, with its customer and its product: Ada bought all three products, Bo a pen and a pad, Cy only ink.

Which customers bought every product? By eye, only Ada. The question is how to ask a database, whose language turns out to have no word for "every".`);
    sec("A table as a formula");
    md(r`The engine's quantifiers range over sets of numbers, so write each order as one number, the customer in the tens digit and the product in the units: Ada's ink is 12, Bo's pad is 23, and the orders table is $\{11, 12, 13, 21, 23, 32\}$. Then "customer $c$ bought product $p$" says that some row of the table is that pair:
$$\exists o \in \mathit{orders},\ o = 10c + p.$$
SQL asks it the same way, as a search through the rows:

‹‹‹sql
EXISTS (SELECT * FROM orders o WHERE o.customer = c AND o.product = p)
‹‹‹

Did Bo (customer 2) buy a pad (product 3)? Did he buy ink (product 2)?`.replace(/‹‹‹/g, "```"));
    m(`∃ o ∈ ${O}, o = 10*2 + 3`, { work: true });
    m(`∃ o ∈ ${O}, o = 10*2 + 2`, { work: true });
    sec("SQL has no “for every”");
    md(r`A SQL condition can say ‹EXISTS› and ‹NOT EXISTS›, and has nothing for "for every". Lesson 4's law for negating a quantifier gives it anyway:
$$\forall p,\ \varphi(p) \;\equiv\; \lnot \exists p,\ \lnot \varphi(p).$$
"Customer $c$ bought every product" is "there is no product that $c$ did not buy": two ‹NOT EXISTS›, one inside the other.

‹‹‹sql
SELECT name FROM customers c
WHERE NOT EXISTS (              -- there is no product p
  SELECT * FROM products p
  WHERE NOT EXISTS (            -- that c did not buy
    SELECT * FROM orders o
    WHERE o.customer = c.id AND o.product = p.id));
‹‹‹

Read each ‹NOT EXISTS› as $\lnot\exists$. For Ada, customer 1, the "for every" form holds:`.replace(/‹‹‹/g, "```"));
    m(`∀ p ∈ ${P}, ∃ o ∈ ${O}, o = 10*1 + p`, { work: true });
    md(r`For Bo the query's condition is false. Without its outer $\lnot$ it is an $\exists$, and its witness is the product Bo did not buy, product 2, the ink:`);
    m(`¬∃ p ∈ ${P}, ¬∃ o ∈ ${O}, o = 10*2 + p`);
    m(`∃ p ∈ ${P}, ¬∃ o ∈ ${O}, o = 10*2 + p`, { work: true });
    md(r`For every customer, the two forms agree. That is the law, checked on this table:`);
    m(`∀ c ∈ ${C}, ((¬∃ p ∈ ${P}, ¬∃ o ∈ ${O}, o = 10c + p) ↔ (∀ p ∈ ${P}, ∃ o ∈ ${O}, o = 10c + p))`, { work: true });
    md(r`
> [!mistake]
> Both negations matter. Drop the inner ‹NOT› and the query asks for customers with no product they *did* buy, those with no orders at all. Drop the outer one and it asks for customers who missed *some* product: Bo and Cy.
`);
    sec("The query that answers another question");
    md(r`A shorter query looks as if it asks the same thing:

‹‹‹sql
SELECT DISTINCT name FROM customers c
JOIN orders o ON o.customer = c.id
WHERE o.product IN (SELECT id FROM products);
‹‹‹

It keeps a customer who has some order of some product: $\exists p\, \exists o$, "bought something", where the question was $\forall p\, \exists o$. On this table it returns Ada, Bo and Cy. The engine finds a customer for whom the two questions have different answers:`.replace(/‹‹‹/g, "```"));
    m(`∃ c ∈ ${C}, ((∃ p ∈ ${P}, ∃ o ∈ ${O}, o = 10c + p) ∧ ¬(∀ p ∈ ${P}, ∃ o ∈ ${O}, o = 10c + p))`, { work: true });
    md(r`
> [!mistake]
> A test table where Ada is the only customer passes both queries: she bought something, and she bought everything. A query is tested on a table where the questions differ, here a customer like Bo, who bought some products and not others. The formula above is a search for one.
`);
    sec("No products at all");
    md(r`Before the shop lists anything, the products table is empty. Who has bought every product? The ‹NOT EXISTS› query returns every customer, Cy too: there is no product they did not buy. That is how $\forall$ over the empty set behaves in logic as well. It is a long $\land$ of no conditions at all, so there is no counterexample, and it is true:`);
    m(`∀ p ∈ {}, ∃ o ∈ ${O}, o = 10*3 + p`);
    md(r`
> [!note] A query by counting
> Another common query counts: group the orders by customer and keep the groups with as many products as the products table has (‹GROUP BY customer HAVING COUNT(DISTINCT product) = (SELECT COUNT(*) FROM products)›). On this shop it gives the same answer, Ada. With no products it gives none: the count to reach is 0, a customer with orders has more, and a customer without orders has no group at all. The two queries were never the same formula; the empty table is where that shows.
`);
    sec("Exercises");
    md(r`Each question is about the shop above. Write it as a formula in a cell of your own, with the orders as ‹${O}›, and answer ‹true› or ‹false›.`);
    ex(`∃ p ∈ ${P}, ∀ c ∈ ${C}, ∃ o ∈ ${O}, o = 10c + p`, r`Is there a product that every customer bought?`, [
      r`"There is a product $p$ such that every customer $c$ bought $p$": $\exists p\, \forall c$, then "bought" as before.`,
      r`Cy bought only ink. Did Bo buy ink?`,
    ], { hide: true });
    ex(`∀ p ∈ ${P}, ∃ c ∈ ${C}, ∃ o ∈ ${O}, o = 10c + p`, r`Was every product bought by at least one customer?`, [
      r`$\forall p\, \exists c$: the same two quantifiers as the last question, in the other order.`,
    ], { hide: true });
    ex(`∃ c ∈ ${C}, ¬∃ o ∈ ${O}, o = 10c + 3`, r`Is there a customer who never bought a pad (product 3)?`, [
      r`In SQL: ‹EXISTS› a customer for whom ‹NOT EXISTS› an order of product 3: $\exists c\, \lnot \exists o$.`,
    ], { hide: true });
    ex(`∀ c ∈ ${C}, ((¬∃ o ∈ ${O}, o = 10c + 1) ↔ c = 3)`, r`This query returns the customers who never bought a pen:

‹‹‹sql
SELECT name FROM customers c
WHERE NOT EXISTS (SELECT * FROM orders o WHERE o.customer = c.id AND o.product = 1);
‹‹‹

Is Cy the only customer it returns?`.replace(/‹‹‹/g, "```"), [
      r`"Cy is the only one" says: for every customer $c$, the condition holds exactly when $c$ is Cy, customer 3.`,
      r`$\forall c,\ (\lnot \exists o,\ o = 10c + 1) \leftrightarrow c = 3$.`,
    ], { hide: true });
    sec("In Lean");
    md(r`In Lean the table is a list of pairs, and "$c$ bought $p$" is a pair being in the list. Over a list, ‹∀ p ∈ products› and ‹∃ p ∈ products› are finite checks, and ‹decide› makes them element by element, as the engine did.`);
    lean(r`def orders : List (Nat × Nat) := [(1, 1), (1, 2), (1, 3), (2, 1), (2, 3), (3, 2)]
def customers : List Nat := [1, 2, 3]
def products : List Nat := [1, 2, 3]

/-- Customer c bought product p: the pair is a row of the table. -/
abbrev bought (c p : Nat) : Prop := (c, p) ∈ orders

theorem ada_bought_all : ∀ p ∈ products, bought 1 p := by decide`);
    lx(r`theorem bo_missed_one : ∃ p ∈ products, ¬ bought 2 p := by`, r`Prove that Bo missed some product.`, r`  decide`, [
      r`A statement over the lists ‹products› and ‹orders›: ‹decide› checks it.`,
      r`Or by hand: the witness is product 2, ‹exact ⟨2, by decide, by decide⟩›.`,
    ]);
    lx(r`theorem no_product_for_all : ¬ ∃ p ∈ products, ∀ c ∈ customers, bought c p := by`, r`Prove that no product was bought by every customer.`, r`  decide`, [
      r`The same tactic: ‹decide› tries each product and each customer.`,
    ]);
    md(r`The law that turned "for every" into ‹NOT EXISTS NOT EXISTS› is one theorem, for any predicate. One direction is lesson 3's kind of proof:`);
    lx(r`theorem not_exists_not_of_forall (α : Type) (B : α → Prop) : (∀ x, B x) → ¬ ∃ x, ¬ B x := by`, r`Prove that if every $x$ has $B$, there is no $x$ without it.`, r`  intro h ⟨x, hx⟩
  exact hx (h x)`, [
      r`‹¬ ∃ x, ¬ B x› is a function from a proof of the ‹∃› to ‹False›: introduce ‹h›, then the pair ‹⟨x, hx⟩›.`,
      r`‹hx : ¬ B x› and ‹h x : B x› contradict each other: ‹exact hx (h x)›.`,
    ]);
    md(r`The other direction, from "no product they did not buy" to "every product", is the kind lesson 3 could not prove without excluded middle: to produce ‹B x› you must know whether ‹B x› holds. For a table you do. Whether a pair is in a list is **decidable**, settled by looking, and for a decidable statement excluded middle is a theorem, ‹Decidable.em›, not an axiom:`);
    lean(r`theorem forall_of_not_exists_not (α : Type) (B : α → Prop) [DecidablePred B] :
    (¬ ∃ x, ¬ B x) → ∀ x, B x := by
  intro h x
  cases Decidable.em (B x) with
  | inl hb => exact hb
  | inr hn => exact absurd ⟨x, hn⟩ h

#print axioms forall_of_not_exists_not`);
    md(r`So the double ‹NOT EXISTS› is the "for every" it stands for, with no appeal to choice, because a table can be looked through, row by row.`);
    md(r`
> [!summary]
> SQL has $\exists$ (‹EXISTS›) and $\lnot$ (‹NOT›), and De Morgan's law for quantifiers builds $\forall$ from them: $\forall p\ \varphi \equiv \lnot\exists p\ \lnot\varphi$, a ‹NOT EXISTS› inside a ‹NOT EXISTS›. A shorter query that joins and filters asks $\exists$ instead, and a table where the two differ shows it. Over the empty table $\forall$ is true. In Lean, ‹decide› checks such statements over lists, and on a decidable predicate the law needs no excluded middle.
`);
  });

  add("05-induction.chalk", "Induction on the natural numbers", "Why checking is not enough, and induction as a recipe that produces a proof for any n: dominoes, sums, and proofs in Lean.", ({ sec, md, m, ex, lean, lx, sc }) => {
    sec("Induction on the natural numbers");
    md(r`
> [!goal]
> Prove a statement for every natural number from two finite pieces: a base case and a step from $n$ to $n + 1$.
`);
    md(r`Euler's polynomial passed 39 checks before it failed. Fermat did worse: $2^{2^n} + 1$ is prime for $n = 0, 1, 2, 3, 4$ (it is 3, 5, 17, 257 and 65537), and he believed it always was.`);
    m("∀ n ∈ 0..4, prime(2^(2^n) + 1)");
    m("(2^(2^5) + 1) / 641");
    md(r`Euler found that the very next one, $2^{32} + 1 = 4294967297$, is $641 \times 6700417$. No number of checks proves a statement about every $n$. So what could?`);
    sec("A step instead of a list");
    md(r`Is $1 + 2 + \cdots + n = \dfrac{n(n+1)}{2}$? Drag ‹n› and compare.`);
    m("let n = 5", { slider: [1, 30, 1] });
    m("sum(k, k, 1, n)");
    m("n(n+1)/2");
    m("∀ n ∈ 1..20, sum(k, k, 1, n) = n(n+1)/2");
    md(r`Twenty more checks. Instead, show how each case gives the next. If the sum up to $k$ is $\frac{k(k+1)}{2}$, the sum up to $k + 1$ adds $k + 1$, and the formula should then give $\frac{(k+1)(k+2)}{2}$. The difference is zero for every $k$:`);
    m("expand(k(k+1)/2 + (k+1) - (k+1)(k+2)/2)");
    md(r`That one identity, with the case $n = 1$ ($1 = \frac{1 \cdot 2}{2}$), is a proof for every $n$. For $n = 1000$, start at 1 and apply the step 999 times: the argument is a recipe that produces the proof for any $n$ you name.`);
    sc(dominoScene);
    md(r`
> [!theorem] Induction
> If $P(0)$ holds, and $P(n)$ implies $P(n + 1)$ for every $n$, then $P(n)$ holds for every natural number $n$.
`);
    md(r`
> [!mistake]
> Both halves are needed, and the step alone can look convincing. Let $P(n)$ say $n = n + 1$. If $n = n + 1$ then, adding 1, $n + 1 = n + 2$: the step holds for every $n$. But $P(0)$ says $0 = 1$, so no domino is ever pushed, and $P(n)$ is false for every $n$.
`);
    md(r`
> [!note] Why it works
> Every $n$ is reached from $0$ by finitely many steps of $+1$. In Lean this is not an axiom but the way ‹Nat› is defined: a natural number is ‹zero› or ‹succ n›, and the ‹induction› tactic is the recursion that follows that definition.
`);
    md(r`In Lean, define the sum by recursion and prove the formula (doubled, to stay in ‹Nat›):`);
    lean(r`def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo n + (n + 1)

#eval (List.range 8).map sumTo

theorem sumTo_formula (n : Nat) : 2 * sumTo n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumTo, Nat.mul_add, ih]
    grind`);
    md(r`The ‹succ› case has the **induction hypothesis** ‹ih : 2 * sumTo k = k * (k + 1)› and must prove the formula for ‹k + 1›. Unfolding ‹sumTo› once and using ‹ih› leaves the identity above, which ‹grind› finishes.`);
    sec("Odd numbers");
    md(r`
> [!try]
> Add up the first few odd numbers: $1$, $1 + 3$, $1 + 3 + 5$, $1 + 3 + 5 + 7$. Guess the formula, then find its induction step in the picture.
`);
    sc(oddSquareScene);
    md(r`The sum of the first $n$ odd numbers is $n^2$, and the picture is the induction step: $n^2 + (2n + 1) = (n + 1)^2$.`);
    sec("Writing a recursive definition");
    md(r`To prove this in Lean, the sum needs a definition, and ‹1 + 3 + ⋯› is not one. A definition by recursion answers two questions, and they are induction's base case and step again:
1. **What is it at 0?** The sum of no odd numbers is 0.
2. **Given the answer for $n$, what is the answer for $n + 1$?** The same sum with one more odd number added.`);
    md(r`Which odd number is added? Number them from 0, as ‹Nat› counts: the odd number at position $k$ is $2k + 1$, so 1 is at position 0, 3 at position 1 and 5 at position 2. The first $n$ odd numbers are at positions $0$ to $n - 1$. Going from $n$ of them to $n + 1$ adds the one at position $n$, which is $2n + 1$.`);
    lean(r`def oddSum : Nat → Nat
  | 0 => 0
  | n + 1 => oddSum n + (2 * n + 1)

#eval (List.range 8).map oddSum

example : oddSum 3 = 0 + 1 + 3 + 5 := rfl`);
    md(r`Read ‹| n + 1 => oddSum n + (2 * n + 1)› as "the sum of $n + 1$ odd numbers is the sum of $n$ of them, plus the next one". Lean computes ‹oddSum 3› by using that line until it reaches ‹0›:
$$\mathit{oddSum}\ 3 = \mathit{oddSum}\ 2 + 5 = (\mathit{oddSum}\ 1 + 3) + 5 = ((\mathit{oddSum}\ 0 + 1) + 3) + 5 = 0 + 1 + 3 + 5,$$
which is what the ‹example› checks, with ‹rfl›.`);
    md(r`
> [!note] Recursion and loops
> If you think in loops, here is the same sum as one:
>
> ‹‹‹ts
> function oddSum(n: number): number {
>   let total = 0;
>   for (let k = 0; k < n; k++) total = total + (2 * k + 1);
>   return total;
> }
> ‹‹‹
>
> The loop starts from 0 and adds $1$, then $3$, then $5$. The recursive definition describes one pass of it: if ‹total› is the sum of the first $n$ odd numbers, the next pass adds $2n + 1$ to make the sum of the first $n + 1$. The loop counts up from 0. The definition starts from $n$ and asks for the case below, down to 0. Both do the same additions in the same order. [Loop invariants](#course=logic&lesson=5&app=1) writes loops in Lean like this.
`.replace(/‹‹‹/g, "```"));
    md(r`
> [!tip] Trust the case below
> When you write the ‹n + 1› line, do not trace the recursion all the way down. Assume ‹oddSum n› is already right, and ask only what one more step adds. That is what an induction proof's step does with its hypothesis, and it is why proofs about recursive definitions are by induction: the recursive call ‹oddSum n› is the case the hypothesis is about.
`);
    md(r`
> [!mistake]
> The usual slip is adding the wrong term. In the ‹n + 1› line, ‹n› is the number of terms *before* the step, so the term added is the one at position ‹n›. Writing ‹2 * n - 1›, the term at position ‹n - 1›, adds each odd number one step late: the values are the squares shifted along by one. (‹Nat› has no negative numbers, so ‹2 * 0 - 1› is ‹0›.)
`);
    lean(r`def oddSumLate : Nat → Nat
  | 0 => 0
  | n + 1 => oddSumLate n + (2 * n - 1)

#eval (List.range 8).map oddSumLate`);
    md(r`Running a definition on its first few inputs, as with ‹#eval› here, is the quickest way to catch this before you try to prove anything about it.`);
    sec("Exercises");
    md(r`First check, then prove. Answer ‹true› or ‹false›:`);
    ex("∀ n ∈ 1..15, 2^n ≥ n + 1", r`Is $2^n \ge n + 1$ for $n$ from 1 to 15?`, []);
    ex("∀ n ∈ 1..20, sum(2k - 1, k, 1, n) = n^2", r`Is the sum of the first $n$ odd numbers $n^2$, for $n$ up to 20?`, [r`$1 = 1$, $1 + 3 = 4$, $1 + 3 + 5 = 9$.`]);
    lx(r`theorem oddSum_eq (n : Nat) : oddSum n = n * n := by`, r`Prove that ‹oddSum›, defined above, adds up to $n^2$: the sum of the first $n$ odd numbers is $n^2$.`, r`  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [oddSum, ih]
    grind`, [r`‹induction n with›, then a case for ‹zero› and one for ‹succ k ih›.`, r`In the ‹succ› case, ‹simp only [oddSum, ih]› leaves ‹k * k + (2 * k + 1) = (k + 1) * (k + 1)›: the picture's step.`]);
    md(r`
> [!tip] Where the names come from
> The proofs below use facts from Lean's library by name, such as ‹Nat.pow_succ : n ^ (m + 1) = n ^ m * n›. Such names follow a convention, the statement read as words (‹pow_succ› is "a power of a successor"), and Lean can search for them: put ‹exact?› or ‹rw?› where the proof goes. [Finding a theorem](#course=lean&lesson=7) shows how.
`);
    lx(r`theorem lt_two_pow' (n : Nat) : n + 1 ≤ 2 ^ n := by`, r`Prove $n + 1 \le 2^n$ for every $n$.`, r`  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega`, [r`The step: from $k + 1 \le 2^k$, show $k + 2 \le 2^k \cdot 2$.`, r`‹rw [Nat.pow_succ]› turns ‹2 ^ (k + 1)› into ‹2 ^ k * 2›; then ‹omega› treats ‹2 ^ k› as a number.`]);
    md(r`Until now the definitions were given and you proved things about them. In the next exercises you write the definition too, by answering the two questions: what it is at ‹0›, and how the answer for ‹n + 1› comes from the answer for ‹n›. The theorem is the definition's specification: Lean accepts your work when the definition meets it, for every $n$. A table of answers cannot: it would have to stop somewhere, and the theorem is about every $n$ after that too.`);
    lx(r`theorem double_spec (n : Nat) : double n = 2 * n := by`, r`Define ‹double› by recursion, adding as you go, without multiplying (no ‹*›); then prove that it doubles every number.`, r`  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [double, ih]
    omega`, [
      r`The definition: ‹double 0› is ‹0›, and each step up adds 2: ‹double (n + 1)› is ‹double n + 2›.`,
      r`The proof is by induction, like ‹oddSum_eq›: ‹simp only [double, ih]› unfolds one step and uses the hypothesis, and ‹omega› finishes the arithmetic.`,
    ], {
      start: `  induction n with
  | zero => sorry
  | succ k ih => sorry`,
      def: { start: `def double : Nat → Nat
  | 0 => sorry
  | n + 1 => sorry`, solution: `def double : Nat → Nat
  | 0 => 0
  | n + 1 => double n + 2`, forbid: ["*", "Nat.mul", "HMul.hMul", "mul", "<<<", "shiftLeft"] },
    });
    md(r`In ‹double› each step adds the same amount. In the next one, each step uses the value before it: the answer for ‹n + 1› is made from the answer for ‹n›, not just added to.`);
    lx(r`theorem pow2_spec (n : Nat) : pow2 n = 2 ^ n := by`, r`Define ‹pow2 n›, two to the power $n$, by recursion, without ‹^›; then prove that it is ‹2 ^ n›.`, r`  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [pow2, ih, Nat.pow_succ]
    omega`, [
      r`At ‹0›: $2^0 = 1$, not ‹0›. Each step up doubles: $2^{n+1} = 2 \cdot 2^n$, so ‹pow2 (n + 1)› is ‹2 * pow2 n›.`,
      r`The proof: ‹simp only [pow2, ih, Nat.pow_succ]› unfolds one step, uses the hypothesis, and turns ‹2 ^ (k + 1)› into ‹2 ^ k * 2›; ‹omega› finishes, treating ‹2 ^ k› as a number.`,
    ], {
      start: `  induction n with
  | zero => sorry
  | succ k ih => sorry`,
      def: { start: `def pow2 : Nat → Nat
  | 0 => sorry
  | n + 1 => sorry`, solution: `def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n`, forbid: ["^", "Nat.pow", "HPow.hPow", "pow", "<<<", "shiftLeft"] },
    });
    md(r`The last one is a sum again, like ‹oddSum›. Mind which term the step adds.`);
    lx(r`theorem powSum_spec (n : Nat) : powSum n + 1 = 2 ^ n := by`, r`Define ‹powSum n›, the sum of the first $n$ powers of two, $1 + 2 + 4 + \cdots$, by recursion; then prove that it is one less than $2^n$. (Without subtraction: write the sum, not its closed form $2^n - 1$.)`, r`  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [powSum, Nat.pow_succ]
    omega`, [
      r`The first $n$ powers of two are $2^0, 2^1, \ldots, 2^{n-1}$. The sum of none of them is ‹0›.`,
      r`Going from $n$ terms to $n + 1$ adds the power at position $n$, which is $2^n$, not $2^{n+1}$: ‹powSum (n + 1)› is ‹powSum n + 2 ^ n›. Check with ‹#eval (List.range 6).map powSum›: 0, 1, 3, 7, 15, 31.`,
      r`The proof: ‹simp only [powSum, Nat.pow_succ]› leaves ‹powSum k + 2 ^ k + 1 = 2 ^ k * 2›, and ‹omega› finishes it from ‹ih : powSum k + 1 = 2 ^ k›.`,
    ], {
      start: `  induction n with
  | zero => sorry
  | succ k ih => sorry`,
      def: { start: `def powSum : Nat → Nat
  | 0 => sorry
  | n + 1 => sorry`, solution: `def powSum : Nat → Nat
  | 0 => 0
  | n + 1 => powSum n + 2 ^ n`, forbid: ["-", "Nat.sub", "HSub.hSub", "sub", "pred"] },
    });
    md(r`
> [!summary]
> Induction proves $P(n)$ for every $n$ from a base case and a step: a recipe that builds the proof for any $n$ you name. Checking cases finds mistakes; the step is the proof. In Lean, ‹induction› splits the goal into those two cases and hands the step its hypothesis. A recursive definition has the same two parts, its value at ‹0› and how the value at ‹n + 1› comes from the value at ‹n›, which is why proofs about it are by induction.
`);
    md(r`
> [!note] Application: loop invariants
> A loop is proved correct the same way, by a statement that holds before it and is kept by every pass. [Loop invariants](#course=logic&lesson=5&app=1), an optional notebook beside this lesson, proves a summing loop and a running maximum, in Lean.
`);
    md(r`The step here only ever used the case just before. To show 12 has a prime factor, 11 is no help; 12's factors 2, 3, 4 and 6 are. The next lesson lets the step use any smaller case.`);
  });

  app("05a-loop-invariants.chalk", "Loop invariants", "A loop proved correct the way induction proves a formula: a statement true before the loop and kept by every pass, then the same loop in Lean, its invariant proved by induction, and a running maximum.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Loop invariants");
    md(r`
> [!goal]
> Prove that a loop computes what it should, by a statement that is true when the loop starts and stays true after every pass: induction, on the number of passes.
`);
    md(r`An application of lesson 5, outside the course's order: nothing later depends on it. Its Lean uses ‹sumTo› and ‹sumTo_formula› from the lesson.`);
    md(r`
‹‹‹ts
function sumTo(n: number): number {
  let i = n, total = 0;
  while (i > 0) {
    total = total + i;
    i = i - 1;
  }
  return total;
}
‹‹‹
`.replace(/‹‹‹/g, "```"));
    md(r`Running it for $n = 4$ adds $4$, then $3$, $2$ and $1$: ‹total› is 0, 4, 7, 9, 10. Testing a few $n$ is lesson 5's "checking is not proving" again. What stays the same from pass to pass? After each pass, what is already in ‹total›, plus what the loop will still add, $1 + 2 + \cdots + i$, is the whole answer:
$$\mathit{total} + (1 + 2 + \cdots + i) = 1 + 2 + \cdots + n.$$
At the start $\mathit{total} = 0$ and $i = n$, so it holds. When the loop stops, $i = 0$, nothing is left to add, and it says $\mathit{total} = 1 + 2 + \cdots + n$: the answer.`);
    md(r`Does a pass keep it? A pass turns ‹total› into $\mathit{total} + i$ and $i$ into $i - 1$. With $1 + \cdots + i = \frac{i(i+1)}{2}$, the left side after a pass minus the left side before is zero:`);
    m("expand((t + i) + (i - 1)i/2 - (t + i(i + 1)/2))");
    md(r`
> [!definition] Loop invariant
> A **loop invariant** is a statement about the loop's variables that
> 1. holds when the loop starts;
> 2. is kept by every pass: if it holds before a pass (and the loop's condition does, since the pass runs), it holds after;
> 3. when the condition fails and the loop stops, says what the function promises.
>
> The first two are induction on the number of passes, a base case and a step, so the invariant holds after any number of them. The third uses it at the end.
`);
    md(r`
> [!mistake]
> "‹total› is the sum so far" is true but not enough: it never mentions $n$, so when the loop stops it says nothing about the answer. A good invariant ties what is done to what is left.
`);
    sec("The loop in Lean");
    md(r`Lean has no ‹while›. A loop is a function that calls itself with the variables' new values, ‹i› first: ‹sumLoop (i + 1) total› is one pass, then the rest of the loop from ‹i› and ‹total + (i + 1)›.`);
    lean(r`def sumLoop : Nat → Nat → Nat
  | 0, total => total
  | i + 1, total => sumLoop i (total + (i + 1))

#eval sumLoop 4 0
#eval (List.range 8).map (fun n => sumLoop n 0)`);
    md(r`The invariant, with lesson 5's ‹sumTo› for $1 + \cdots + i$: what the loop returns from here is what it has, plus what is left.`);
    lean(r`theorem sumLoop_inv (i total : Nat) : sumLoop i total = total + sumTo i := by
  induction i generalizing total with
  | zero => rfl
  | succ k ih =>
    simp only [sumLoop, sumTo, ih]
    omega`);
    md(r`A pass changes ‹total› as well as ‹i›: ‹sumLoop (k + 1) total› is ‹sumLoop k (total + (k + 1))›. So the step needs the induction hypothesis at a *different* total, and ‹induction i generalizing total› gives it for every total: ‹ih : ∀ total, sumLoop k total = total + sumTo k›. In the TypeScript, it is the invariant being about whatever ‹total› holds at that pass.`);
    md(r`
> [!mistake]
> Without ‹generalizing total›, the hypothesis is about the starting total only, and the step is stuck:

‹‹‹
theorem sumLoop_inv (i total : Nat) : sumLoop i total = total + sumTo i := by
  induction i with
  | zero => rfl
  | succ k ih =>
    simp only [sumLoop, sumTo]
    omega
-- ih : sumLoop k total = total + sumTo k
-- ⊢ sumLoop k (total + (k + 1)) = total + (sumTo k + (k + 1))
-- error: omega could not prove the goal
‹‹‹

The goal is about ‹sumLoop k (total + (k + 1))›, and ‹ih› only about ‹sumLoop k total›.
`.replace(/‹‹‹/g, "```"));
    md(r`The function's promise is the invariant at the start, ‹total = 0›:`);
    lx(r`theorem sumLoop_correct (n : Nat) : 2 * sumLoop n 0 = n * (n + 1) := by`, r`Prove that the loop, started at ‹0›, adds $1 + \cdots + n$: twice it is $n(n+1)$.`, r`  rw [sumLoop_inv, Nat.zero_add]
  exact sumTo_formula n`, [
      r`‹rw [sumLoop_inv]› turns ‹sumLoop n 0› into ‹0 + sumTo n›, and ‹Nat.zero_add› drops the ‹0 +›.`,
      r`What is left is lesson 5's ‹sumTo_formula n›.`,
    ]);
    sec("A running maximum");
    md(r`
‹‹‹ts
function maxOf(xs: number[]): number {
  let best = 0;
  for (const x of xs) {
    best = Math.max(best, x);
  }
  return best;
}
‹‹‹

The invariant: ‹best› is at least every element seen so far. In Lean the loop walks down the list, and its invariant is two statements about what it returns from any ‹best›: at least ‹best›, and at least every element left.`.replace(/‹‹‹/g, "```"));
    lean(r`def maxLoop : List Nat → Nat → Nat
  | [], best => best
  | x :: xs, best => maxLoop xs (max best x)

#eval maxLoop [3, 9, 2, 7] 0`);
    lx(r`theorem best_le (xs : List Nat) (best : Nat) : best ≤ maxLoop xs best := by`, r`Prove that the loop never returns less than the ‹best› it starts with.`, r`  induction xs generalizing best with
  | nil => exact Nat.le_refl best
  | cons x xs ih =>
    have h := ih (max best x)
    simp only [maxLoop]
    omega`, [
      r`Induction on the list, generalizing ‹best›, since a pass changes it: ‹induction xs generalizing best with›, cases ‹nil› and ‹cons x xs ih›.`,
      r`For ‹nil›, ‹maxLoop [] best› is ‹best›: ‹exact Nat.le_refl best›.`,
      r`For ‹cons›, ‹ih (max best x)› says ‹max best x ≤ maxLoop xs (max best x)›. Name it with ‹have h := …›, unfold one pass with ‹simp only [maxLoop]›, and ‹omega›, which knows ‹max›, finishes.`,
    ], { start: `  induction xs generalizing best with
  | nil => sorry
  | cons x xs ih => sorry` });
    md(r`The second half follows, and uses the first for the element just passed:`);
    lean(r`theorem elem_le (xs : List Nat) (best : Nat) : ∀ y ∈ xs, y ≤ maxLoop xs best := by
  induction xs generalizing best with
  | nil => intro y hy; cases hy
  | cons x xs ih =>
    intro y hy
    simp only [maxLoop]
    cases hy with
    | head => have h := best_le xs (max best x); omega
    | tail _ hy => exact ih (max best x) y hy`);
    md(r`
> [!note] What the invariant does not say
> These two prove that ‹maxLoop xs 0› is at least every element, not that it is one of them: for the empty list it returns 0, which is in no list. A promise needs an invariant that mentions it. "The answer is an element" would need a second one: ‹best› is the start or one of the elements passed.
`);
    sec("Exercises");
    ex("expand((t + (2i - 1)) + (i - 1)^2 - (t + i^2))", r`A loop adds the first $n$ odd numbers: ‹while (i > 0) { total = total + (2*i - 1); i = i - 1; }›, from ‹total = 0›, ‹i = n›. Its invariant is $\mathit{total} + i^2 = n^2$. Simplify the invariant's left side after a pass minus before it, $(\mathit{total} + (2i - 1)) + (i - 1)^2 - (\mathit{total} + i^2)$, with ‹t› for ‹total›. The pass keeps the invariant when it is 0.`, [
      r`Expand $(i - 1)^2 = i^2 - 2i + 1$.`,
    ]);
    md(r`In the next exercise you write the loop too, and the theorem, its invariant, is the specification.`);
    lx(r`theorem powLoop_inv (k acc : Nat) : powLoop k acc = acc * 2 ^ k := by`, r`Define ‹powLoop k acc›, a loop that doubles ‹acc›, ‹k› times, without ‹^›; then prove its invariant: it returns ‹acc› times $2^k$.`, r`  induction k generalizing acc with
  | zero => simp [powLoop]
  | succ k ih =>
    simp only [powLoop, ih, Nat.pow_succ]
    grind`, [
      r`The loop: with 0 passes left it returns ‹acc›; with ‹k + 1›, it runs the rest from ‹acc * 2›: ‹powLoop (k + 1) acc = powLoop k (acc * 2)›.`,
      r`A pass changes ‹acc›, so the induction generalizes it: ‹induction k generalizing acc with›.`,
      r`‹zero›: ‹simp [powLoop]›. ‹succ›: ‹simp only [powLoop, ih, Nat.pow_succ]› leaves ‹acc * 2 * 2 ^ k = acc * (2 ^ k * 2)›, and ‹grind› finishes.`,
    ], {
      start: `  induction k generalizing acc with
  | zero => sorry
  | succ k ih => sorry`,
      def: { start: `def powLoop : Nat → Nat → Nat
  | 0, acc => sorry
  | k + 1, acc => sorry`, solution: `def powLoop : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => powLoop k (acc * 2)`, forbid: ["^", "pow", "Nat.pow", "HPow", "<<<", "shiftLeft"] },
    });
    lx(r`theorem powLoop_correct (k : Nat) : powLoop k 1 = 2 ^ k := by`, r`Prove that started from 1, the loop computes $2^k$.`, r`  rw [powLoop_inv, Nat.one_mul]`, [
      r`The invariant at ‹acc = 1›: ‹rw [powLoop_inv]›, then ‹Nat.one_mul› drops the ‹1 *›.`,
    ]);
    md(r`
> [!summary]
> A loop invariant is a statement true before the loop and kept by every pass, so by induction it holds when the loop stops; it should tie what is done to what is left, so that at the end it says the answer. In Lean a loop is a function that calls itself with its new values, and its invariant is proved by induction generalizing every variable a pass changes.
`);
  });

  add("06-strong-induction.chalk", "Strong induction", "When the step needs more than the case before: prime factors, making change, and why strong induction, weak induction and well-ordering are one principle.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Strong induction");
    md(r`
> [!goal]
> Prove statements whose step needs any smaller case, not just the one before, and see why that is no stronger than ordinary induction.
`);
    md(r`Try ordinary induction on "every $n \ge 2$ has a prime factor". The step assumes 11 has a prime factor and must show that 12 does. That is no help: 12 is $2 \times 6$, and the cases that help are its factors, which can be anywhere below it.`);
    md(r`The fix is to assume more. When proving $P(n)$, assume $P(m)$ for every $m < n$, not only for $n - 1$:`);
    md(r`
> [!theorem] Strong induction
> To prove $P(n)$ for every natural number $n$, it is enough to prove one step, for every $n$:
>
> *if $P(m)$ holds for every $m < n$, then $P(n)$ holds.*
>
> Ordinary induction proves $P(n + 1)$ from $P(n)$ alone. Here the proof of $P(n)$ may use all of $P(0), P(1), \ldots, P(n - 1)$.
`);
    md(r`There is no separate base case: for $n = 0$ the hypothesis is about no numbers at all, so $P(0)$ must be proved outright, and the same happens for any $n$ the argument cannot reduce.`);
    sec("Every number has a prime factor");
    md(r`
> [!example] Prime factors
> Every $n \ge 2$ has a prime factor $p$: a prime with $p \mid n$. If $n$ is prime, it is its own, $p = n$. If not, $n = ab$ with $2 \le a < n$. By the hypothesis for $a$, $a$ has a prime factor $p$, and since $p \mid a$ and $a \mid n$, $p \mid n$ too. The step uses the case $a$, which can be any number below $n$, not $n - 1$.
`);
    md(r`The same claim, checked for every $n$ up to 60: for each $n$ there is a $p$ between 2 and $n$ that is prime and divides it.`);
    m("∀ n ∈ 2..60, ∃ p ∈ 2..n, prime(p) ∧ p ∣ n");
    md(r`In Lean, "prime" needs a definition first: at least 2, and divisible only by 1 and itself.`);
    lean(r`def IsPrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p`);
    md(r`So far a lesson's exercises have given you the statement and asked for the proof. The next one turns that around. The proof is written, and it follows the example step by step. The statement is yours: define what "‹n› has a prime factor" means, so that the proof proves it. A proof only fits the statement it was written for, so if Lean accepts the proof, your definition says what the box says.`);
    lx(r`theorem has_prime_factor (n : Nat) (h : 2 ≤ n) : HasPrimeFactor n := by`, r`Define ‹HasPrimeFactor n›, "‹n› has a prime factor", using ‹IsPrime›, so that the proof below checks. Leave the proof as it is.`, PRIME_FACTOR_PROOF, [
      r`Read the box: a prime factor of $n$ is a number $p$ that is prime and divides $n$. "There is a $p$ such that …" is ‹∃ p, …›, and "and" is ‹∧›.`,
      r`‹∃ p, IsPrime p ∧ p ∣ n›. Type ‹∣› as ‹\mid›: it is not the ‹|› on the keyboard.`,
      r`A weaker definition, such as ‹∃ p, IsPrime p›, is also true, but it does not say what the box claims, and the proof does not fit it. Each branch of the proof ends by giving a ‹p› with both facts, prime and dividing ‹n›.`,
    ], {
      start: PRIME_FACTOR_PROOF,
      def: { start: `def HasPrimeFactor (n : Nat) : Prop :=
  sorry`, solution: `def HasPrimeFactor (n : Nat) : Prop :=
  ∃ p, IsPrime p ∧ p ∣ n` },
    });
    sec("Postage stamps");
    md(r`
> [!try]
> With stamps of 3 and 5, which amounts can you make exactly, and which not? Find the largest one you cannot make before reading on.
`);
    m("∀ n ∈ 8..40, ∃ a ∈ 0..14, ∃ b ∈ 0..8, n = 3a + 5b");
    m("∃ a ∈ 0..3, ∃ b ∈ 0..2, 7 = 3a + 5b");
    md(r`7 cannot be made; every amount from 8 on can. Make 8, 9 and 10 directly, and any $n \ge 11$ from $n - 3$ plus one stamp of 3. The step reaches back three, to a case strong induction lets it use, so it needs three base cases.`);
    lean(r`theorem stamps (n : Nat) (h : 8 ≤ n) : ∃ a b, n = 3 * a + 5 * b := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    if h8 : n = 8 then exact ⟨1, 1, by omega⟩
    else if h9 : n = 9 then exact ⟨3, 0, by omega⟩
    else if h10 : n = 10 then exact ⟨0, 2, by omega⟩
    else
      obtain ⟨a, b, hab⟩ := ih (n - 3) (by omega) (by omega)
      exact ⟨a + 1, b, by omega⟩`);
    md(r`‹induction n using Nat.strongRecOn› gives ‹ih : ∀ m < n, 8 ≤ m → ∃ a b, …›: the statement for every smaller ‹m›.`);
    sec("Fibonacci numbers");
    lean(r`def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

#eval (List.range 12).map fib`);
    md(r`Each Fibonacci number uses the two before it, so a proof about them uses two earlier cases, and needs two base cases.`);
    lx(r`theorem fib_lt_two_pow (n : Nat) : fib n < 2 ^ n := by`, r`Prove $F_n < 2^n$ by strong induction.`, r`  induction n using Nat.strongRecOn with
  | _ n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | k + 2 =>
      have h1 := ih k (by omega)
      have h2 := ih (k + 1) (by omega)
      rw [fib, Nat.pow_succ, Nat.pow_succ]
      rw [Nat.pow_succ] at h2
      omega`, [
      r`Start with ‹induction n using Nat.strongRecOn with | _ n ih => ›, then ‹match n with› for ‹0›, ‹1› and ‹k + 2›.`,
      r`For ‹k + 2›: ‹ih k (by omega)› and ‹ih (k + 1) (by omega)› are the two earlier cases.`,
      r`$F_k + F_{k+1} < 2^k + 2^{k+1} \le 2^{k+2}$. Rewrite the powers with ‹Nat.pow_succ› so ‹omega› sees ‹2 ^ k› as one number.`,
    ]);
    sec("Three forms of one principle");
    md(r`Strong induction assumes more, so it looks stronger. It is not:`);
    md(r`
> [!theorem] Weak induction, strong induction, well-ordering
> These are equivalent: each proves the others.
>
> - Strong induction gives weak: its hypothesis includes the case $n - 1$.
> - Weak gives strong: apply weak induction to $Q(n)$ = "$P(m)$ for every $m < n$".
> - Well-ordering (every non-empty set of naturals has a least element) gives strong induction: if $P$ failed somewhere, take the least $n$ where it fails; $P$ holds below $n$, so the step gives $P(n)$, a contradiction.
`);
    md(r`The first two say that each kind of induction hypothesis can be built from the other. Strong to weak is short: a proof that may use every smaller case can use just the one before. Weak to strong takes a trick. Ordinary induction on $P$ itself only hands the step $P(n)$, so prove a bigger statement instead, one that carries every case so far:
$$Q(k):\quad P(m) \text{ for every } m < k.$$
In dominoes, $Q(k)$ says the first $k$ are down. $Q(0)$ is about no dominoes at all, so it holds. If $Q(k)$ holds, the strong step turns "every case below $k$" into $P(k)$, and $Q(k)$ with $P(k)$ is $Q(k + 1)$. So $Q(k)$ holds for every $k$ by ordinary induction, and $P(n)$ follows from $Q(n + 1)$.`);
    md(r`Prove both directions in Lean, for any property ‹P› of the natural numbers.`);
    lx(r`theorem weak_of_strong (P : Nat → Prop) (h0 : P 0) (step : ∀ n, P n → P (n + 1)) (n : Nat) : P n := by`, r`Strong induction gives weak: prove ordinary induction, with ‹induction n using Nat.strongRecOn›.`, r`  induction n using Nat.strongRecOn with
  | _ n ih =>
    match n with
    | 0 => exact h0
    | k + 1 => exact step k (ih k (by omega))`, [
      r`Start as in ‹fib_lt_two_pow›: ‹induction n using Nat.strongRecOn with | _ n ih =>›, then ‹match n with› for ‹0› and ‹k + 1›.`,
      r`For ‹0› there is nothing smaller to use, and ‹h0› is the answer.`,
      r`For ‹k + 1›, of all the smaller cases ‹ih› offers, use only ‹k›: ‹ih k (by omega)› is ‹P k›, and ‹step k› turns it into ‹P (k + 1)›.`,
    ]);
    lx(r`theorem strong_of_weak (P : Nat → Prop) (step : ∀ n, (∀ m < n, P m) → P n) (n : Nat) : P n := by`, r`Weak induction gives strong: prove strong induction with ordinary ‹induction› only (no ‹Nat.strongRecOn›), through $Q(k)$, "‹P m› for every ‹m < k›".`, r`  have below : ∀ k, ∀ m < k, P m := by
    intro k
    induction k with
    | zero =>
      intro m hm
      exact absurd hm (Nat.not_lt_zero m)
    | succ k ih =>
      intro m hm
      by_cases h : m < k
      · exact ih m h
      · have hmk : m = k := by omega
        rw [hmk]
        exact step k ih
  exact below (n + 1) n (by omega)`, [
      r`The start has the plan: ‹below› is $Q(k)$ for every ‹k›, proved by ordinary induction, and the last line takes ‹P n› from $Q(n + 1)$.`,
      r`‹zero›: after ‹intro m hm›, ‹hm : m < 0› cannot hold. ‹exact absurd hm (Nat.not_lt_zero m)› says so.`,
      r`‹succ k ih›: ‹ih› is $Q(k)$, ‹∀ m < k, P m›. After ‹intro m hm› (‹hm : m < k + 1›), either ‹m < k›, and ‹ih m h› is the answer, or ‹m = k›, and ‹step k ih› proves ‹P k›. Split with ‹by_cases h : m < k›; in the second case ‹omega› proves ‹m = k›, and ‹rw› puts ‹k› for ‹m›.`,
    ], {
      start: `  have below : ∀ k, ∀ m < k, P m := by
    intro k
    induction k with
    | zero => sorry
    | succ k ih => sorry
  exact below (n + 1) n (by omega)`,
    });
    md(r`The last form is the one lesson 9 generalizes: induction works along any relation with no infinite descending chain.`);
    sec("Exercises");
    ex("∀ n ∈ 12..50, ∃ a ∈ 0..12, ∃ b ∈ 0..10, n = 4a + 5b", r`With stamps of 4 and 5, can every amount from 12 to 50 be made exactly? Answer ‹true› or ‹false›.`, [r`12, 13, 14 and 15 directly; then reach back by 4.`]);
    ex("∃ a ∈ 0..3, ∃ b ∈ 0..3, 11 = 4a + 5b", r`Can 11 be made from stamps of 4 and 5? Answer ‹true› or ‹false›.`, [r`Try $b = 0, 1, 2$.`]);
    md(r`
> [!try]
> The largest amount that cannot be made is 7 with stamps of 3 and 5, and 11 with stamps of 4 and 5. Guess the rule for stamps of $a$ and $b$ with no common factor, and test it on 3 and 7.
`);
    md(r`It is $ab - a - b$ (Sylvester, 1884): $15 - 8 = 7$, $20 - 9 = 11$, and $21 - 10 = 11$ for 3 and 7.`);
    md(r`
> [!summary]
> Strong induction lets the step use every smaller case, with as many base cases as the step reaches back. It proves nothing ordinary induction cannot, but it fits arguments that split $n$ into smaller pieces.
`);
    md(r`Natural numbers are built from $0$ by $+1$, and induction follows that construction. Lists and trees are built too, from smaller lists and trees. The next lesson gives them their own induction.`);
  });

  add("07-structural-induction.chalk", "Structural induction", "The same idea for anything defined by constructors: lists, trees, expressions, and a small simplifier proved sound.", ({ sec, md, lean, lx }) => {
    sec("Structural induction");
    md(r`
> [!goal]
> Prove properties of recursive data (lists, trees, expressions) by induction on how they are built, and prove a small program transformation correct.
`);
    md(r`Lesson 5 said Lean's induction on ‹Nat› is not an axiom: it comes from how ‹Nat› is built, from ‹zero› by ‹succ›. A base case for ‹zero›, a step for ‹succ›. Other types are built the same way. A list is either empty, ‹[]›, or an element in front of a shorter list, ‹x :: xs›.`);
    md(r`
> [!try]
> Guess the induction principle for lists: what must you prove to know $P$ holds for every list?
`);
    md(r`
> [!definition] Structural induction
> A type defined by constructors has an induction principle with a case per constructor, and a hypothesis for each recursive part. For lists: prove $P([\,])$, and $P(xs) \to P(x :: xs)$ for every $x$ and $xs$. Natural numbers are the special case ‹zero› and ‹succ n›.
`);
    sec("Lists");
    lean(r`def len {α : Type} : List α → Nat
  | [] => 0
  | _ :: xs => len xs + 1

theorem len_append {α : Type} (xs ys : List α) : len (xs ++ ys) = len xs + len ys := by
  induction xs with
  | nil => simp [len]
  | cons x xs ih => simp [len, ih]; omega`);
    md(r`Induction is on ‹xs›, the list that ‹++› recurses on: ‹(x :: xs) ++ ys = x :: (xs ++ ys)›, which is exactly where the hypothesis applies. Induction on ‹ys› would get stuck, since ‹++› does nothing with ‹ys› until ‹xs› runs out.`);
    sec("Trees");
    lean(r`inductive Tree where
  | leaf
  | node (l : Tree) (v : Nat) (r : Tree)

def Tree.mirror : Tree → Tree
  | .leaf => .leaf
  | .node l v r => .node r.mirror v l.mirror

def Tree.size : Tree → Nat
  | .leaf => 0
  | .node l _ r => l.size + 1 + r.size`);
    md(r`
> [!try]
> A ‹node› is built from two smaller trees. How many induction hypotheses should its case get?
`);
    md(r`Two, one for each subtree: the recipe needs the property for both parts before it can build it for the whole.`);
    lx(r`theorem Tree.mirror_mirror (t : Tree) : t.mirror.mirror = t := by`, r`Mirroring twice gives back the tree.`, r`  induction t with
  | leaf => rfl
  | node l v r ihl ihr => simp [Tree.mirror, ihl, ihr]`, [r`‹induction t with | leaf => … | node l v r ihl ihr => …›.`, r`In the ‹node› case, unfold ‹Tree.mirror› and use both hypotheses: ‹simp [Tree.mirror, ihl, ihr]›.`]);
    lx(r`theorem Tree.size_mirror (t : Tree) : t.mirror.size = t.size := by`, r`Mirroring keeps the size.`, r`  induction t with
  | leaf => rfl
  | node l v r ihl ihr => simp [Tree.mirror, Tree.size, ihl, ihr]; omega`, [r`As before, but ‹simp› leaves the sizes of the two sides in the other order: ‹omega› swaps them.`]);
    sec("A simplifier, proved sound");
    md(r`Expressions are trees too. Here is a tiny language of sums and products, what an expression means, and a simplifier that removes additions of zero:`);
    lean(r`inductive Ex where
  | num (n : Nat)
  | add (a b : Ex)
  | mul (a b : Ex)

def Ex.eval : Ex → Nat
  | .num n => n
  | .add a b => a.eval + b.eval
  | .mul a b => a.eval * b.eval

def Ex.simp : Ex → Ex
  | .add a b =>
    match a.simp, b.simp with
    | .num 0, b' => b'
    | a', .num 0 => a'
    | a', b' => .add a' b'
  | .mul a b => .mul a.simp b.simp
  | e => e

#eval (Ex.add (.num 0) (.mul (.num 3) (.add (.num 4) (.num 0)))).simp.eval`);
    md(r`
> [!note] Soundness is a fold
> A simplifier is **sound** when it never changes what an expression means. Checking examples cannot show that, for the reason lesson 4 gave; structural induction can: if simplifying the parts keeps their values, simplifying the whole does. ChalkMath's engine argues the same way: a rewrite rule proved to keep the value keeps it inside any larger term, by a structural induction, and the dot on a step says whether its rule has such a proof.
`);
    lx(r`theorem Ex.simp_sound (e : Ex) : e.simp.eval = e.eval := by`, r`Prove the simplifier sound: it keeps the value of every expression.`, r`  induction e with
  | num n => rfl
  | add a b iha ihb =>
    simp only [Ex.simp]
    split <;> simp_all [Ex.eval]
  | mul a b iha ihb => simp [Ex.simp, Ex.eval, iha, ihb]`, [
      r`Induction on ‹e›: three cases, and ‹add› and ‹mul› each get two hypotheses.`,
      r`In the ‹add› case, ‹simp only [Ex.simp]› exposes the ‹match›, and ‹split› gives one goal per branch.`,
      r`Each branch knows what ‹a.simp› and ‹b.simp› are; ‹simp_all [Ex.eval]› combines that with the hypotheses.`,
    ]);
    md(r`
> [!summary]
> Every inductive type comes with its own induction: a case per constructor and a hypothesis per recursive part. Lists, trees and syntax trees are proved about the same way as numbers, and "a transformation keeps the meaning" is a structural induction.
`);
    md(r`
> [!note] Application: a compiler, proved correct
> ‹Ex.simp› is a small optimizer. [A tiny compiler, proved correct](#course=logic&lesson=7&app=1), an optional notebook beside this lesson, adds variables and constant folding, compiles expressions to a stack machine, and proves both never change what an expression computes, by the same structural induction.
`);
    md(r`Every induction so far ran along a relation: "is one less than", "is less than", "is a part of". Which relations can induction run along? First, relations themselves, and what it means to close one up.`);
  });

  app("07a-tiny-compiler.chalk", "A tiny compiler, proved correct", "Expressions with variables, constant folding, and a compiler to a stack machine, each proved to keep the value of every expression by structural induction, the way verified compilers are built.", ({ sec, md, lean, lx }) => {
    sec("A tiny compiler, proved correct");
    md(r`
> [!goal]
> Build a constant-folding optimizer and a compiler to a stack machine for a small language of expressions, and prove in Lean that neither changes what any expression computes.
`);
    md(r`An application of lesson 7, outside the course's order: nothing later depends on it. It assumes lesson 7's structural induction and its simplifier ‹Ex.simp›, and goes two steps further: an optimizer that computes what it can ahead of time, and a compiler.`);
    md(r`
> [!note] Why prove a compiler
> A compiler that is wrong in a rare case turns a correct program into a wrong one, and testing the program cannot catch it: the bug is in a tool the tests trust. CompCert, a C compiler used in aircraft software, is proved correct in the proof assistant Rocq with exactly the method below, a structural induction per pass. When researchers generated millions of random C programs to find compiler bugs, they found hundreds in GCC and LLVM and none in CompCert's proved passes.
`);
    sec("Expressions and what they mean");
    md(r`An expression is a number, a variable, a sum or a product. What it means depends on the values of its variables, so the evaluator takes an **environment** ‹env›, a function from variable names to numbers:`);
    lean(r`inductive Arith where
  | num (n : Nat)
  | var (x : String)
  | add (a b : Arith)
  | mul (a b : Arith)
  deriving Repr, DecidableEq

def Arith.eval (env : String → Nat) : Arith → Nat
  | .num n => n
  | .var x => env x
  | .add a b => a.eval env + b.eval env
  | .mul a b => a.eval env * b.eval env

/-- x is 5, every other variable 0 -/
def env5 : String → Nat := fun x => if x = "x" then 5 else 0

#eval (Arith.add (.var "x") (.mul (.num 2) (.num 3))).eval env5`);
    sec("Constant folding");
    md(r`**Constant folding** does at compile time what does not depend on the variables: ‹2 * 3› becomes ‹6›, ‹0 + e› and ‹1 * e› become ‹e›. Write it as two **smart constructors**, which build a sum or a product but simplify when they can, and a pass that rebuilds the expression with them from the leaves up:`);
    lean(r`def Arith.addOpt : Arith → Arith → Arith
  | .num a, .num b => .num (a + b)
  | .num 0, e => e
  | e, .num 0 => e
  | a, b => .add a b

theorem Arith.addOpt_eval (env : String → Nat) (a b : Arith) :
    (Arith.addOpt a b).eval env = a.eval env + b.eval env := by
  unfold Arith.addOpt
  split <;> simp_all [Arith.eval]`);
    md(r`The theorem is the whole of ‹addOpt›'s correctness: whichever case fires, the result means the sum of what ‹a› and ‹b› mean. ‹split› makes a goal per case of the ‹match›, and in each ‹simp_all› knows which case it is in (that ‹a› is ‹.num 0›, say) and finishes with arithmetic.`);
    lx(r`theorem Arith.mulOpt_spec : (∀ env a b, (Arith.mulOpt a b).eval env = a.eval env * b.eval env) ∧
    Arith.mulOpt (.num 2) (.num 3) = .num 6 ∧ Arith.mulOpt (.num 1) (.var "x") = .var "x" ∧
    Arith.mulOpt (.var "x") (.num 1) = .var "x" := by`, r`Define ‹Arith.mulOpt›, the smart constructor for products: multiply two numbers, and drop a factor ‹1› on either side. The statement asks for both halves of the job: it keeps the value of every product, and it does fold these three.`, r`  refine ⟨fun env a b => ?_, rfl, rfl, rfl⟩
  unfold Arith.mulOpt
  split <;> simp_all [Arith.eval]`, [
      r`Copy ‹addOpt›'s shape: a ‹match› on both arguments, the case of two numbers first.`,
      r`‹| .num a, .num b => .num (a * b)›, then ‹| .num 1, e => e›, ‹| e, .num 1 => e› and ‹| a, b => .mul a b›.`,
      r`The proof is ‹addOpt_eval›'s, after ‹refine› splits off the three examples, which ‹rfl› computes.`,
    ], { start: "  refine ⟨fun env a b => ?_, rfl, rfl, rfl⟩\n  unfold Arith.mulOpt\n  split <;> simp_all [Arith.eval]", def: { start: "def Arith.mulOpt (a b : Arith) : Arith := sorry", solution: "def Arith.mulOpt : Arith → Arith → Arith\n  | .num a, .num b => .num (a * b)\n  | .num 1, e => e\n  | e, .num 1 => e\n  | a, b => .mul a b", forbid: [] } });
    md(r`
> [!try]
> Why not also fold $0 \cdot e$ to $0$? It is right for these expressions. In a language where evaluating $e$ can fail or print, would it still be?
`);
    md(r`With both smart constructors, the pass itself is a structural recursion: fold the parts, then rebuild. It turns ‹x + 2 * 3› into ‹x + 6›, and ‹0 + 1 * x› into ‹x›; the last section runs it, once your ‹mulOpt› is written.`);
    lean(r`def Arith.fold : Arith → Arith
  | .add a b => Arith.addOpt a.fold b.fold
  | .mul a b => Arith.mulOpt a.fold b.fold
  | e => e`);
    lx(r`theorem Arith.fold_eval (env : String → Nat) (e : Arith) : e.fold.eval env = e.eval env := by`, r`Prove constant folding sound: it keeps the value of every expression, in every environment.`, r`  induction e with
  | num n => rfl
  | var x => rfl
  | add a b iha ihb => simp [Arith.fold, Arith.addOpt_eval, Arith.eval, iha, ihb]
  | mul a b iha ihb => simp [Arith.fold, Arith.mulOpt_spec.1, Arith.eval, iha, ihb]`, [
      r`Induction on ‹e›, a case per constructor. For a number or a variable, ‹fold› does nothing: ‹rfl›.`,
      r`In the ‹add› case, unfold ‹Arith.fold›; ‹Arith.addOpt_eval› turns the smart constructor into a sum, and the hypotheses say the folded parts mean what the parts do.`,
      r`‹simp [Arith.fold, Arith.addOpt_eval, Arith.eval, iha, ihb]›; for ‹mul›, the first half of ‹Arith.mulOpt_spec›, which is ‹Arith.mulOpt_spec.1›.`,
    ]);
    md(r`This is how a verified compiler is organized: each local rewrite gets a lemma of its own, and one structural induction stitches them into the pass. Adding a rewrite adds a case to a smart constructor and nothing to the induction.`);
    sec("Compiling to a stack machine");
    md(r`A **stack machine** runs a list of instructions against a stack of numbers. ‹push n› puts ‹n› on top; ‹load x› puts the value of ‹x›; ‹add› and ‹mul› take the top two and put back their sum or product. The JVM, WebAssembly and many pocket calculators work this way. A sum compiles to the code for its left part, then its right part, then ‹add›:`);
    lean(r`inductive Instr where
  | push (n : Nat)
  | load (x : String)
  | add
  | mul
  deriving Repr

def exec (env : String → Nat) : List Instr → List Nat → List Nat
  | [], st => st
  | .push n :: is, st => exec env is (n :: st)
  | .load x :: is, st => exec env is (env x :: st)
  | .add :: is, b :: a :: st => exec env is ((a + b) :: st)
  | .mul :: is, b :: a :: st => exec env is ((a * b) :: st)
  | _ :: is, st => exec env is st

def Arith.compile : Arith → List Instr
  | .num n => [.push n]
  | .var x => [.load x]
  | .add a b => a.compile ++ b.compile ++ [.add]
  | .mul a b => a.compile ++ b.compile ++ [.mul]

#eval (Arith.add (.var "x") (.mul (.num 2) (.num 3))).compile
#eval exec env5 (Arith.add (.var "x") (.mul (.num 2) (.num 3))).compile []`);
    md(r`The last case of ‹exec› skips an ‹add› or ‹mul› that finds fewer than two numbers. Compiled code never meets it, and the proof below shows why without having to say so.`);
    md(r`The compiler is correct when the code for ‹e›, run on an empty stack, leaves exactly the value of ‹e›. The obvious proof gets stuck:

‹‹‹lean
theorem compile_ok (env : String → Nat) (e : Arith) :
    exec env e.compile [] = [e.eval env] := by
  induction e with
  | num n => rfl
  | var x => rfl
  | add a b iha ihb => simp [Arith.compile, Arith.eval]
  | mul a b iha ihb => simp [Arith.compile, Arith.eval]
-- error: unsolved goals
-- case add
-- iha : exec env a.compile [] = [Arith.eval env a]
-- ihb : exec env b.compile [] = [Arith.eval env b]
-- ⊢ exec env (a.compile ++ (b.compile ++ [Instr.add])) [] = [Arith.eval env a + Arith.eval env b]
‹‹‹

The hypothesis is about ‹a.compile› run alone on an empty stack. In the goal it runs with more code after it, and ‹b.compile› runs on a stack that already holds ‹a›'s value. The hypothesis is too weak to be used where it is needed.`.replace(/‹‹‹/g, "```"));
    md(r`
> [!definition] Strengthening the statement
> When the induction hypothesis is too weak, prove *more*: a statement general enough that the parts' cases are instances of it. Here, say what ‹e.compile› does in any context: followed by any code ‹is›, on any stack ‹st›, it pushes ‹e›'s value and carries on with ‹is›. ‹induction e generalizing is st› then gives hypotheses for every ‹is› and ‹st›, and the ‹add› case uses ‹a›'s with ‹b.compile ++ [.add] ++ is› as the code after it.
`);
    lx(r`theorem Arith.compile_exec (env : String → Nat) (e : Arith) (is : List Instr) (st : List Nat) :
    exec env (e.compile ++ is) st = exec env is (e.eval env :: st) := by`, r`Prove the strengthened statement: the code for ‹e›, followed by any code, on any stack, pushes the value of ‹e› and runs the rest.`, r`  induction e generalizing is st with
  | num n => rfl
  | var x => rfl
  | add a b iha ihb => simp [Arith.compile, List.append_assoc, iha, ihb, exec, Arith.eval]
  | mul a b iha ihb => simp [Arith.compile, List.append_assoc, iha, ihb, exec, Arith.eval]`, [
      r`‹induction e generalizing is st with›: the hypotheses then hold for every ‹is› and ‹st›.`,
      r`A number or a variable is one instruction, and ‹exec› runs it: ‹rfl›.`,
      r`For ‹add›: reassociate the code with ‹List.append_assoc› so it reads ‹a.compile ++ (b.compile ++ ([.add] ++ is))›; then ‹iha›, then ‹ihb›, then one step of ‹exec›. ‹simp [Arith.compile, List.append_assoc, iha, ihb, exec, Arith.eval]› does all of it.`,
    ]);
    lx(r`theorem Arith.compile_correct (env : String → Nat) (e : Arith) :
    exec env e.compile [] = [e.eval env] := by`, r`Now the statement that got stuck follows from the strong one: no code after, an empty stack.`, r`  simpa [exec] using Arith.compile_exec env e [] []`, [
      r`‹Arith.compile_exec env e [] []› is ‹exec env (e.compile ++ []) [] = exec env [] [e.eval env]›.`,
      r`‹simpa [exec] using …› removes the ‹++ []› and runs the empty program.`,
    ]);
    sec("The whole pipeline");
    md(r`An optimizing compiler folds, then compiles. With your ‹mulOpt› written, here is both, on ‹x + 2 * 3› and on ‹0 + 1 * x›:`);
    lean(r`#eval (Arith.add (.var "x") (.mul (.num 2) (.num 3))).fold
#eval (Arith.add (.var "x") (.mul (.num 2) (.num 3))).fold.compile
#eval (Arith.add (.num 0) (.mul (.num 1) (.var "x"))).fold.compile`);
    md(r`Its correctness is the two theorems chained: no new induction.`);
    lx(r`theorem Arith.pipeline_correct (env : String → Nat) (e : Arith) :
    exec env e.fold.compile [] = [e.eval env] := by`, r`Prove that folding and then compiling keeps the value.`, r`  rw [Arith.compile_correct, Arith.fold_eval]`, [
      r`The compiler is correct for every expression, ‹e.fold› among them: ‹rw [Arith.compile_correct]›.`,
      r`That leaves ‹[e.fold.eval env] = [e.eval env]›, which is ‹Arith.fold_eval›.`,
    ]);
    md(r`
> [!summary]
> A pass of a compiler is a structural recursion, and its correctness a structural induction: a lemma per local rewrite, one induction to stitch them. When the hypothesis is too weak, as for the compiler, strengthen the statement to cover every context the parts appear in. Passes compose: the correctness of the pipeline is the theorems of its passes, chained.
`);
  });

  add("08-relations.chalk", "Relations", "When do two things count as the same? Properties with counterexamples, closures as what you are forced to add, equivalence classes, and a deduplication bug.", ({ sec, md, m, ex }) => {
    sec("Relations");
    md(r`
> [!goal]
> Decide the properties of a relation and point to the pairs that break them; compute closures; read an equivalence relation as a partition.
`);
    md(r`A service receives requests and drops duplicates. One day an action goes missing: a request was dropped as a duplicate when it was not one. Which requests should count as "the same"? The answer is a relation, and the bug, at the end of this lesson, is a fact about two relations.`);
    md(r`
> [!definition] Relation
> A **relation** on a set $S$ is a set of pairs $(x, y)$ of elements of $S$; write $x \mathrel{R} y$ when $(x, y)$ is one of them. Draw it as a graph: an arrow from $x$ to $y$ for each pair.
`);
    m("let R = rel({a, b, c}; a->b, b->c, b->b)");
    sec("Properties");
    md(r`"Is the same as" has three properties anyone would insist on: everything is the same as itself; if $x$ is the same as $y$, then $y$ is the same as $x$; and two things the same as a third are the same as each other. "Is at most" keeps the first and the third, and turns the second around: $x \le y$ and $y \le x$ together only when $x = y$.`);
    md(r`
> [!definition] Reflexive, symmetric, antisymmetric, transitive
> $R$ is **reflexive** when $x \mathrel{R} x$ for every $x$; **symmetric** when $x \mathrel{R} y$ gives $y \mathrel{R} x$; **antisymmetric** when $x \mathrel{R} y$ and $y \mathrel{R} x$ give $x = y$; **transitive** when $x \mathrel{R} y$ and $y \mathrel{R} z$ give $x \mathrel{R} z$.
`);
    md(r`Each is a $\forall$, so each falls to one counterexample: a failed check names the element or the pairs that break it, and the graph marks them.`);
    m("reflexive(R)", { work: true });
    m("symmetric(R)", { work: true });
    m("antisymmetric(R)");
    m("transitive(R)", { work: true });
    sec("Closures");
    md(r`
> [!try]
> $P$ below has $a \to b$, $b \to c$ and $c \to d$. If $P$ has to be transitive, which pairs are you forced to add? Is one round of adding enough?
`);
    m("let P = rel({a, b, c, d}; a->b, b->c, c->d)");
    md(r`Step through it: each round adds the pairs that the last round's pairs force. The added pairs are dashed.`);
    m("closure(P, transitive)", { step: 0 });
    md(r`One round is not enough: $(a, d)$ is forced only once $(a, c)$ is there. The rounds stop when nothing new is forced.`);
    md(r`
> [!definition] Closure
> The **transitive closure** of $R$ is the least transitive relation containing it: what you are forced to add, and nothing more. The reflexive and symmetric closures add the pairs $(x, x)$ and the reverse pairs.
`);
    md(r`
> [!theorem] The closure is the least
> Every pair a round adds lies in any transitive relation containing $R$, and the rounds stop only when the relation is transitive. So the result is transitive and inside every transitive relation containing $R$. Both facts are proved in Lean (the dot on each step).
`);
    sec("Equivalence relations and partitions");
    md(r`
> [!definition] Equivalence relation, class, partition
> An **equivalence relation** is reflexive, symmetric and transitive: it says when two elements count as the same. The **class** of $x$ is everything related to it, the classes **partition** the set (every element in exactly one), and the set of classes is the **quotient** $S/{\sim}$.
`);
    md(r`The commonest way to get one: give each element a label, and relate two elements when their labels are equal. That is the **kernel** of the labelling. It is an equivalence for free, because equality of labels is.`);
    m("let K = kernel({r1, r2, r3, r4}; r1->k1, r2->k1, r3->k2, r4->k2)");
    m("equivalence(K)");
    m("classes(K)", { work: true });
    md(r`A relation that is not an equivalence has a closure that is one: everything it is forced to identify.`);
    m("let E = closure(R, equivalence)");
    m("classes(E)");
    sec("Finer and coarser");
    md(r`
> [!definition] Refinement
> $A$ is **finer** than $K$ when every pair of $A$ is a pair of $K$: each class of $A$ lies inside a class of $K$. Then $K$ is **coarser**, and merges more.
`);
    md(r`
> [!example] Deduplicating by key
> Back to the service. Requests $r_1$ and $r_2$ carry key $k_1$ and the same action; $r_3$ and $r_4$ carry key $k_2$ but different actions. Deduplicating by key treats two requests as the same when their keys are equal: the relation $K$ above. What should count as the same is the same key *and* the same payload: the relation $A$.
`);
    m("let A = kernel({r1, r2, r3, r4}; r1->a, r2->a, r3->b, r4->c)");
    m("finer(A, K)", { work: true });
    m("finer(K, A)", { work: true });
    md(r`$K$ is strictly coarser: it merges $r_3$ and $r_4$, which $A$ keeps apart. Dropping $r_4$ as a duplicate of $r_3$ loses an action: the bug. Deduplication is safe exactly when the relation it uses is finer than "same request".`);
    sec("Exercises");
    md(r`Answer properties with ‹true› or ‹false›. Write a relation's pairs as ‹a->b, b->c› (in any order), and classes as ‹{a, b}, {c}›.`);
    m("let S = rel({1, 2, 3}; 1->2, 2->1, 2->3)");
    ex("symmetric(S)", r`Is $S$ symmetric?`, [r`Look for a pair whose reverse is missing.`]);
    ex("closure(S, transitive)", r`Write the transitive closure of $S$: all its pairs.`, [
      r`$1 \to 2 \to 1$ forces $(1, 1)$; $2 \to 1 \to 2$ forces $(2, 2)$; $1 \to 2 \to 3$ forces $(1, 3)$.`,
      r`Then check again: do the new pairs force any more?`,
    ]);
    m("let T = kernel({a, b, c, d, e}; a->x, b->y, c->x, d->y, e->z)");
    ex("classes(T)", r`Write the classes of $T$.`, [r`Group the elements by their label.`]);
    m("let U = kernel({a, b, c, d, e}; a->p, b->p, c->p, d->q, e->q)");
    ex("finer(T, U)", r`Is $T$ finer than $U$: does every class of $T$ lie inside a class of $U$?`, [r`Write out the classes of $U$, then look at the class of $T$ that contains $b$.`]);
    md(r`
> [!summary]
> A relation's properties are checked pair by pair, and a failure is a pair you can point at. A closure adds exactly what a property forces. An equivalence relation is a partition, and comparing two of them (finer, coarser) is how you find out which things get merged that should not be.
`);
    md(r`Induction ran along "one less than" and "is a part of", and both have a property the next lesson names: you cannot step down them forever. Which relations have it, and how do you prove that one does?`);
  });

  add("09-well-founded.chalk", "Well-founded relations and termination", "No infinite descent: why a loop stops, cycles as counterexamples, measures as proofs, and termination in Lean.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Well-founded relations and termination");
    md(r`
> [!goal]
> Recognize a relation with no infinite descent, prove it has none with a measure, and prove that recursive functions terminate.
`);
    md(r`Euclid's algorithm replaces $(a, b)$ by $(b, a \bmod b)$ until $b = 0$: $(48, 18)$, $(18, 12)$, $(12, 6)$, $(6, 0)$. Why does it stop for every input, not just this one? The second number goes down at every step, since $a \bmod b < b$, and a natural number cannot go down forever.`);
    md(r`
> [!definition] Well-founded
> Read $x \mathrel{R} y$ as "$x$ steps to $y$". $R$ is **well-founded** when there is no infinite chain of steps $x_0 \mathrel{R} x_1 \mathrel{R} x_2 \mathrel{R} \cdots$. On a finite set that means exactly: no cycle.
`);
    md(r`This is what made the induction lessons work. Induction is valid along any well-founded relation: if $P$ failed somewhere, the step would point to a smaller place where it fails, and to a smaller one from there, an infinite descent. $<$ on $\mathbb{N}$ is lesson 6's case, and "is a part of" lesson 7's.`);
    m("let R = rel({a, b, c, d}; a->b, b->c, a->c, c->d)");
    m("wellfounded(R)", { work: true });
    m("let C = rel({x, y, z}; x->y, y->z, z->x)");
    m("wellfounded(C)", { work: true });
    sec("Measures");
    md(r`On a big or infinite set you cannot follow every chain. Do what the Euclid argument did: find a number that goes down at every step.`);
    md(r`
> [!theorem] A measure proves termination
> If a function $m$ to the natural numbers goes down along every step ($x \mathrel{R} y$ gives $m(y) < m(x)$), $R$ is well-founded: an infinite chain of steps would be an infinite decreasing chain of natural numbers.
`);
    m("measure(R; a->3, b->2, c->1, d->0)", { work: true });
    m("measure(R; a->3, b->2, c->2, d->0)", { work: true });
    md(r`
> [!try]
> Find a measure for the cycle $C$: numbers for $x$, $y$ and $z$ that go down along all three steps.
`);
    m("measure(C; x->2, y->1, z->0)", { work: true });
    md(r`There is none: going round the cycle would come back to the same value, having gone down at every step. The measure has to land in the natural numbers, too. Into the integers, $0, -1, -2, \dots$ goes down forever, and so does $1, \frac12, \frac14, \dots$ in the rationals: a measure is only as good as the order it lands in.`);
    sec("Termination in Lean");
    md(r`Lean accepts a recursive definition only when it can see that it stops. Structural recursion (on a smaller part) it checks itself; otherwise it asks for a measure with ‹termination_by› and, if needed, a proof that each call decreases it with ‹decreasing_by›. Here is Euclid's algorithm with its measure:`);
    lean(r`def gcd' (a b : Nat) : Nat :=
  if _h : b = 0 then a else gcd' b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (by omega)

#eval gcd' 48 18`);
    md(r`Some functions have no single number that goes down. Ackermann's function calls itself with $m$ smaller and $n$ anything, or with $m$ the same and $n$ smaller:`);
    md(r`
> [!definition] Lexicographic order
> Pairs are compared by their first components, and by the second only when the first are equal, as words are in a dictionary. It is well-founded when both orders are, even though the second component can grow without bound whenever the first goes down.
`);
    lean(r`def ack : Nat → Nat → Nat
  | 0, n => n + 1
  | m + 1, 0 => ack m 1
  | m + 1, n + 1 => ack m (ack (m + 1) n)
termination_by m n => (m, n)

#eval ack 2 3`);
    md(r`In every call either $m$ goes down, or $m$ stays and $n$ goes down. No single number measures it, but the pair does.`);
    sec("Exercises");
    m("let G = rel({s, t, u, v}; s->t, t->u, u->s, u->v)");
    ex("wellfounded(G)", r`Is $G$ well-founded? Answer ‹true› or ‹false›.`, [r`Follow the arrows from $s$.`]);
    m("let H = rel({1, 2, 3, 4, 5}; 5->3, 3->1, 4->2, 5->4, 2->1)");
    ex("measure(H; 1->0, 2->1, 3->1, 4->2, 5->2)", r`Does the measure $1 \mapsto 0$, $2 \mapsto 1$, $3 \mapsto 1$, $4 \mapsto 2$, $5 \mapsto 2$ go down along every step of $H$? Answer ‹true› or ‹false›.`, [r`Check each arrow: the number at its head must be smaller than at its tail.`]);
    lx(r`theorem half_lt (n : Nat) (h : 0 < n) : n / 2 < n := by`, r`Halving a positive number makes it smaller: the measure argument for binary search.`, r`  omega`, [r`‹omega› knows about division by a numeral.`]);
    md(r`
> [!note] The engine's own termination proof
> ChalkMath's simplifier never runs on a step budget. Every rule in its pipeline decreases a well-founded ordering on terms: proved in Lean (‹pipelineOrdered›), or, for rules that hand the work to code the ordering cannot see into (commands, matrix arithmetic), checked on each output. It is the same argument as a measure, only the measure is an ordering on expression trees.
`);
    md(r`
> [!summary]
> Well-founded means no infinite descent; on a finite set, no cycle. A measure into the naturals proves it, a cycle refutes it, and Lean's ‹termination_by› is a measure written down. Every induction in this course ran along a well-founded relation.
`);
    md(r`
> [!note] Application: why your recursion stops
> [Why your recursion stops](#course=logic&lesson=9&app=1), an optional notebook beside this lesson, finds the measures behind binary search, quicksort and a two-phase loop, shows the binary search bug Lean refuses to accept, and meets a function nobody knows a measure for.
`);
    md(r`[Modeling a system in Lean](#course=modeling) puts this course's tools to work on a piece of real code: a permission system in TypeScript, its promises stated as theorems, and the case where the code breaks them.`);
  });

  app("09a-why-recursion-stops.chalk", "Why your recursion stops", "The measure behind binary search, quicksort and a loop with two phases; an off-by-one that Lean refuses; and Collatz, for which nobody knows one.", ({ sec, md, m, lean, lx }) => {
    sec("Why your recursion stops");
    md(r`
> [!goal]
> Find the measure that makes a real recursive function stop, give it to Lean when Lean cannot find it, and read Lean's refusal as a bug report.
`);
    md(r`An application of lesson 9, outside the course's order: nothing later depends on it. It assumes lesson 9's measures and ‹termination_by›, and lesson 7's lists.`);
    sec("Lean looks for a measure first");
    md(r`Lean tries to find a measure itself before it asks for one. Counting from ‹i› up to ‹n› calls itself with a *bigger* argument, and Lean still accepts it: it tries ‹n - i›, which goes down at every call, and proves that it does.`);
    lean(r`def countUp (i n : Nat) : Nat := if i < n then countUp (i + 1) n + 1 else 0

#eval countUp 3 10`);
    md(r`Binary search looks for ‹x› in the part ‹lo ≤ i < hi› of a sorted array: it checks the middle, then searches the half that can contain ‹x›. The part gets shorter at every call, so its length, ‹hi - lo›, is the measure. Lean would find it too; ‹termination_by› writes it down for the reader.`);
    lean(r`def bsearch (a : Array Nat) (x : Nat) (lo hi : Nat) : Option Nat :=
  if lo < hi then
    let mid := (lo + hi) / 2
    if a[mid]! = x then some mid
    else if a[mid]! < x then bsearch a x (mid + 1) hi
    else bsearch a x lo mid
  else none
termination_by hi - lo

#eval bsearch #[1, 3, 4, 7, 9, 12] 9 0 6
#eval bsearch #[1, 3, 4, 7, 9, 12] 5 0 6`);
    sec("A bug Lean refuses");
    md(r`Here is the same search with a one-character slip, ‹mid› where it should be ‹mid + 1›. Most languages run it, and it works on most inputs. Lean does not accept it:

‹‹‹lean
def bsearch (a : Array Nat) (x : Nat) (lo hi : Nat) : Option Nat :=
  if lo < hi then
    let mid := (lo + hi) / 2
    if a[mid]! = x then some mid
    else if a[mid]! < x then bsearch a x mid hi
    else bsearch a x lo mid
  else none
-- error: fail to show termination for
--   bsearch
-- …
-- Could not find a decreasing measure.
-- The basic measures relate at each recursive call as follows:
-- (<, ≤, =: relation proved, ? all proofs failed, _: no proof attempted)
--            lo hi #1
-- 1) 5:29-47  ?  =  ≤
-- 2) 6:9-27   _  <  _
--
-- #1: hi - lo
‹‹‹

The table is Lean's search for a measure, a row per recursive call and a column per candidate: ‹lo›, ‹hi›, and ‹#1›, which is ‹hi - lo›. In call 2, ‹hi› goes down (‹<›). In call 1, ‹hi - lo› only stays the same or goes down (‹≤›), and that is the bug: when ‹hi = lo + 1›, ‹mid› is ‹lo›, so the call is the one already running. Searching ‹#[1, 3]› for ‹5› would loop forever.`.replace(/‹‹‹/g, "```"));
    md(r`
> [!mistake]
> "It terminated on every test" is not termination. The looping input needs the part to be down to two elements with ‹x› past both, which a test suite can easily miss. A termination proof covers every input, and the place where it fails points at the line to fix.
`);
    sec("When no argument goes down");
    md(r`A worker has ‹n› jobs and two phases. When ready, it takes a job and then cools down; when cooling down, it becomes ready again; it stops when it is ready with no jobs left. The result counts its steps.`);
    md(r`Neither argument works as a measure. Taking a job lowers ‹n›; cooling down leaves ‹n› the same and changes the phase, and a ‹Bool› has no order Lean can use. What goes down at every step is the pair: ‹n› first, and the phase, cooling down counted above ready, when ‹n› stays the same. Lesson 9's states and measures check it on the steps from 2 jobs:`);
    m("let W = rel({r2, c1, r1, c0, r0}; r2->c1, c1->r1, r1->c0, c0->r0)");
    m("measure(W; r2->4, c1->3, r1->2, c0->1, r0->0)", { work: true });
    md(r`Here ‹r2› is "ready, 2 jobs" and ‹c1› "cooling down, 1 job", and the measure is $2n$ when ready and $2n + 1$ when cooling down: the pair, flattened into one number.`);
    lx(r`theorem worker_ok : worker true 3 = 6 ∧ worker false 2 = 5 := by`, r`Lean cannot find this function's measure on its own: without ‹termination_by› its error lists what it tried. Replace the ‹sorry› with a measure that works. (‹partial› is ruled out: it gives up on termination, and then nothing can be proved about the function.)`, r`  simp [worker]`, [
      r`Lean's table says the two calls change the arguments as (=, <) and (=, =): in the second call neither argument goes down.`,
      r`A pair is compared first component first, as in lesson 9's Ackermann. Put ‹n› first and a number for the phase second.`,
      r`‹termination_by ready n => (n, if ready then 0 else 1)›: when ‹n› stays the same, the phase goes from cooling down (1) to ready (0).`,
    ], { start: "  simp [worker]", def: { start: "def worker : Bool → Nat → Nat\n  | true, 0 => 0\n  | true, n + 1 => worker false n + 1\n  | false, n => worker true n + 1\ntermination_by ready n => (sorry : Nat)", solution: "def worker : Bool → Nat → Nat\n  | true, 0 => 0\n  | true, n + 1 => worker false n + 1\n  | false, n => worker true n + 1\ntermination_by ready n => (n, if ready then 0 else 1)", forbid: ["partial"] } });
    sec("When the measure needs a proof");
    md(r`Quicksort takes the first element, sorts the smaller ones and the rest separately, and puts the first element between them. The lists it recurses on are not parts of the input, so structural recursion does not apply; their *length* is the measure. Lean can be told the measure but cannot see why it goes down:

‹‹‹lean
def qsort : List Nat → List Nat
  | [] => []
  | x :: xs => qsort (lows x xs) ++ [x] ++ qsort (highs x xs)
termination_by xs => xs.length
-- error: failed to prove termination, possible solutions:
-- …
-- x : Nat
-- xs : List Nat
-- ⊢ (lows x xs).length < xs.length + 1
‹‹‹

The error is a goal: what is left to prove. A filtered list is no longer than the list, ‹List.length_filter_le›, and so it is shorter than ‹x :: xs›. ‹decreasing_by› proves it, for each of the two calls:`.replace(/‹‹‹/g, "```"));
    lean(r`def lows (x : Nat) (xs : List Nat) : List Nat := xs.filter (· < x)
def highs (x : Nat) (xs : List Nat) : List Nat := xs.filter (· ≥ x)

def qsort : List Nat → List Nat
  | [] => []
  | x :: xs => qsort (lows x xs) ++ [x] ++ qsort (highs x xs)
termination_by xs => xs.length
decreasing_by
  all_goals simp only [List.length_cons]
  all_goals exact Nat.lt_succ_of_le (List.length_filter_le _ _)

#eval qsort [3, 1, 4, 1, 5, 9, 2, 6]`);
    lean(r`def without (x : Nat) (xs : List Nat) : List Nat := xs.filter (· ≠ x)`);
    lx(r`theorem dedup_ok : dedup [1, 2, 1, 3, 2] = [1, 2, 3] ∧ dedup [] = [] := by`, r`‹dedup› keeps the first of each value and removes its repeats from the rest, by recursion on ‹without x xs›. Without the two ‹sorry›s Lean rejects it: replace them with the measure and the proof that the measure goes down. (‹partial› is ruled out.)`, r`  simp [dedup, without]`, [
      r`The measure is the list's length, as for ‹qsort›: ‹termination_by xs => xs.length›.`,
      r`Lean is then left with ‹(without x xs).length < xs.length + 1›. ‹without› is a ‹filter›, so ‹qsort›'s proof works for the one call.`,
      r`‹decreasing_by› then ‹simp only [List.length_cons]› and ‹exact Nat.lt_succ_of_le (List.length_filter_le _ _)›.`,
    ], { start: "  simp [dedup, without]", def: { start: "def dedup : List Nat → List Nat\n  | [] => []\n  | x :: xs => x :: dedup (without x xs)\ntermination_by xs => (sorry : Nat)\ndecreasing_by sorry", solution: "def dedup : List Nat → List Nat\n  | [] => []\n  | x :: xs => x :: dedup (without x xs)\ntermination_by xs => xs.length\ndecreasing_by\n  simp only [List.length_cons]\n  exact Nat.lt_succ_of_le (List.length_filter_le _ _)", forbid: ["partial"] } });
    lx(r`theorem bsearch_shrinks (lo hi : Nat) (h : lo < hi) :
    (lo + hi) / 2 - lo < hi - lo ∧ hi - ((lo + hi) / 2 + 1) < hi - lo := by`, r`Prove what Lean proved for ‹bsearch›: both recursive calls make ‹hi - lo› smaller, whenever ‹lo < hi›.`, r`  constructor <;> omega`, [
      r`Two inequalities: ‹constructor› splits the ‹∧›.`,
      r`Each is arithmetic with division by a numeral, which ‹omega› handles: ‹constructor <;> omega›.`,
    ]);
    sec("A function nobody can measure");
    md(r`Take a number; halve it if it is even, otherwise triple it and add one; repeat until it reaches 1. From 27 it takes 111 steps, climbing as high as 9232 on the way. Every number anyone has tried reaches 1, but whether every number does is the **Collatz conjecture**, open since 1937. A measure for this function would prove it.`);
    lean(r`partial def collatz (n : Nat) : Nat :=
  if n ≤ 1 then 0 else if n % 2 = 0 then collatz (n / 2) + 1 else collatz (3 * n + 1) + 1

#eval collatz 27`);
    md(r`‹partial› tells Lean not to look for a measure. It accepts the definition and runs it, but treats the function as a black box: there is no equation to unfold, so nothing about its values can be proved. That is the price, and why the exercises rule it out. A server's main loop, meant never to stop, is the honest use of it.`);
    md(r`
> [!summary]
> Lean looks for a measure itself: an argument, or a difference like ‹hi - lo›. When it fails, its table shows which calls it could not prove smaller, often the bug. A loop whose arguments take turns needs a pair, compared first component first; a measure that is not obviously smaller needs ‹decreasing_by› and a lemma. And some functions, Collatz's among them, nobody can measure: ‹partial› runs them and proves nothing.
`);
  });
}, { leanPrelude: true });

// ---------------------------------------------------------------------------------------------------
// Modeling a system in Lean: one piece of TypeScript, a permission system with wildcard keys, taken
// from code to a model to proofs about it. The TypeScript is written here for the course, in the shape
// such systems have; the lessons quote it a piece at a time, from the strings below (plain strings, as
// its template literals have backticks and ${…}). The Lean is one development across the lessons
// (leanPrelude): the meaning of a set, its properties, expansion, compression and its minimality, the
// template's check, and the expand loop itself against the model.
const tsFence = (lines) => "```ts\n" + lines.join("\n") + "\n```";
const PERMS_TS = [
  "// \"{tenant}-{resource}:{action}\" → allowed",
  "// a * stands for every resource, or every action",
  "type Permissions = Record<string, boolean>;",
  "",
  "const admin: Permissions = { \"tenant1-*:*\": true };",
  "const editor: Permissions = {",
  "  \"tenant1-*:*\": true,        // everything in tenant1,",
  "  \"tenant1-user:*\": false,    // but nothing on users,",
  "  \"tenant1-user:Read\": true,  // except reading them",
  "};",
];
const PARSE_TS = [
  "function parseKey(key: string) {",
  "  const [tenant, rest] = key.split(\"-\");",
  "  const [resource, action] = rest.split(\":\");",
  "  return { tenant, resource, action };",
  "}",
];
const UNIVERSE_TS = [
  "interface Universe {",
  "  tenants: string[];",
  "  resources: string[];",
  "  actions: string[];",
  "}",
];
const EXPAND_TS = [
  "const wildcards = (key: string) => (key.match(/\\*/g) ?? []).length;",
  "",
  "/** Every key written out: a * becomes every name the universe has. */",
  "function expand(perms: Permissions, u: Universe): Permissions {",
  "  const out: Permissions = {};",
  "  // most wildcards first: a more specific key overwrites a broader one",
  "  const entries = Object.entries(perms)",
  "    .sort(([a], [b]) => wildcards(b) - wildcards(a));",
  "  for (const [key, allowed] of entries) {",
  "    const { tenant, resource, action } = parseKey(key);",
  "    for (const r of resource === \"*\" ? u.resources : [resource])",
  "      for (const a of action === \"*\" ? u.actions : [action])",
  "        out[`${tenant}-${r}:${a}`] = allowed;",
  "  }",
  "  return out;",
  "}",
];
const COMPRESS_TS = [
  "/** The fewest keys that say what an expanded set says (grants only). */",
  "function compress(explicit: Permissions, u: Universe): Permissions {",
  "  const out: Permissions = {};",
  "  if (u.resources.length === 0 || u.actions.length === 0) return out;",
  "  for (const t of u.tenants) {",
  "    const ok = (r: string, a: string) => explicit[`${t}-${r}:${a}`] === true;",
  "    const fullRow = (r: string) => u.actions.every((a) => ok(r, a));",
  "    const fullCol = (a: string) => u.resources.every((r) => ok(r, a));",
  "    if (u.resources.every(fullRow)) { out[`${t}-*:*`] = true; continue; }",
  "    for (const r of u.resources.filter(fullRow)) out[`${t}-${r}:*`] = true;",
  "    for (const a of u.actions.filter(fullCol)) out[`${t}-*:${a}`] = true;",
  "    for (const r of u.resources.filter((r) => !fullRow(r)))",
  "      for (const a of u.actions.filter((a) => ok(r, a) && !fullCol(a)))",
  "        out[`${t}-${r}:${a}`] = true;",
  "  }",
  "  return out;",
  "}",
];
const CHECK_TS = [
  "/** What the frontend asks of the set it was sent. */",
  "const can = (perms: Permissions, t: string, r: string, a: string) =>",
  "  [`${t}-${r}:${a}`, `${t}-${r}:*`, `${t}-*:${a}`, `${t}-*:*`]",
  "    .some((k) => perms[k] === true);",
  "",
  "// *ifPermissions=\"doc; tenants: [tenant1]; actions: [Create]; match: any\"",
  "function ifPermissions(perms: Permissions, resource: string,",
  "    tenants: string[], actions: string[], match: \"any\" | \"all\"): boolean {",
  "  const pairs = tenants.flatMap((t) => actions.map((a) => [t, a] as const));",
  "  const allowed = ([t, a]: readonly [string, string]) =>",
  "    can(perms, t, resource, a);",
  "  return match === \"all\" ? pairs.every(allowed) : pairs.some(allowed);",
  "}",
];
const FIXED_SORT_TS = [
  "  // most wildcards first; with as many, grants before denies,",
  "  // so that a deny is written last and wins a tie",
  "  const entries = Object.entries(perms).sort(([a, x], [b, y]) =>",
  "    wildcards(b) - wildcards(a) || Number(y) - Number(x));",
];

course("modeling", "Modeling a system in Lean",
  "One piece of TypeScript, a permission system with wildcard keys, modeled in Lean: what to keep and what to leave out, a specification the code never wrote down, the promises it makes as theorems, the cases it gets wrong, and proofs that what goes over the wire loses nothing and is as small as it can be.",
  "Software verification", (add) => {

  add("01-code-to-model.chalk", "From code to a model", "A permission system in TypeScript, what it promises, and what a model of it keeps: the meaning of a key, not its string, and the rule the string format quietly relies on.", ({ sec, md, lean, lx }) => {
    sec("From code to a model");
    md(r`
> [!goal]
> Read a piece of TypeScript, write down what it promises, and decide what a Lean model of it keeps and what it leaves out.
`);
    md(r`This course models one piece of code in Lean, the way you would at work: read the code, write down what it is for, find the questions it leaves open, and prove what it promises, or find where it fails. It assumes [Lean from zero](#course=lean); the ‹∃› and ‹∀› proofs of [Logic and proof technique](#course=logic)'s lessons 3 and 4 help from lesson 3 on.`);
    md(r`The code is a permission system for an app with several **tenants** (customer accounts), each with **resources** (documents, invoices, users, reports) and **actions** on them (create, read, delete). A **role** is a permission set: an object whose keys name a tenant, a resource and an action, and whose values say yes or no. A ‹*› in a key stands for every resource, or every action.

${tsFence(PERMS_TS)}`);
    md(r`The code does three things with a set.

1. **Expand** it: replace every ‹*› by the names it stands for, so that each key names one tenant, one resource and one action. With four resources and three actions, ‹"tenant1-*:*": true› becomes twelve keys.
2. **Compress** the expanded set to the fewest keys that say the same, to send to the browser.
3. **Check** it in the page, with an Angular directive: ‹*ifPermissions="doc; tenants: [tenant1]; actions: [Create]; match: any"› shows an element when some (‹any›) or every (‹all›) pair of a listed tenant and action is allowed on ‹doc›.

Each comes with a promise. Expanding changes nothing a set allows. Compressing loses no information, and the result is as small as it can be. The directive shows an element exactly when the set allows what it asks.`);
    md(r`
> [!note] What "the same" means
> All three promises say that two sets *mean the same*, and nothing in the code says what a set means. There is no definition of what a set allows other than the code itself. Writing that definition down is the first job of a model, and lesson 2 does it.
`);
    sec("What the model keeps");
    md(r`A model is not a translation. It keeps what the promises are about and leaves the rest out: here, what each key says (which tenant, which resource or all of them, which action or all of them) and its value. It leaves out the strings the keys are written in, the JSON they travel as, and Angular. Each of those is a decision to write down, because a bug in what the model leaves out is a bug the model cannot see.`);
    md(r`The strings are a good example. The code takes a key apart like this:

${tsFence(PARSE_TS)}`);
    lean(r`#eval "tenant1-doc:Read".splitOn "-"
#eval "acme-eu-doc:Read".splitOn "-"`);
    md(r`
> [!mistake]
> A tenant named ‹acme-eu› splits into three parts, and ‹parseKey› keeps the first two: tenant ‹acme›, resource ‹eu›, and the action is gone. The format works only when no name contains ‹-›, ‹:› or ‹*›. The code relies on that rule and nothing checks it. It is the first finding of this course, and it came from asking what the model is allowed to assume.
`);
    md(r`So the model starts from keys already taken apart. A part of a key is a name or ‹*›: an ‹inductive› type with two choices, the second carrying a name, as a tree's ‹node› carries a number. A key is a ‹structure› of three parts, and a set is a list of keys with their values:`);
    lean(r`/-- One part of a key: a name, or * for every name. -/
inductive Pat (α : Type) where
  | any
  | is (x : α)
  deriving Repr, DecidableEq

/-- A key, "{tenant}-{resource}:{action}", with its parts kept apart. -/
structure Key (T R A : Type) where
  tenant : T
  res : Pat R
  act : Pat A
  deriving Repr, DecidableEq

/-- A permission set: keys and their values, as the TypeScript object's entries. -/
abbrev Perms (T R A : Type) := List (Key T R A × Bool)`);
    md(r`‹Pat α› works for names of any type ‹α›, and ‹Key T R A› for any types of tenants, resources and actions: the theorems of later lessons hold for every app, not only one. A list is a modeling choice too. An object has no repeated keys and no order anyone means anything by; a list has both. Lesson 2 proves that what a set allows ignores the order and the repeats, which is what makes the list a faithful model of the object.`);
    sec("A small world");
    md(r`To run examples, a small world: two tenants, four resources and three actions, the lists of them the frontend knows (its **universe**), and a way to write a set the way the TypeScript does, to compare:`);
    lean(r`inductive Tenant where
  | t1 | t2
  deriving Repr, DecidableEq

inductive Res where
  | doc | invoice | user | report
  deriving Repr, DecidableEq

inductive Act where
  | create | read | delete
  deriving Repr, DecidableEq

def tenants : List Tenant := [.t1, .t2]
def resources : List Res := [.doc, .invoice, .user, .report]
def actions : List Act := [.create, .read, .delete]

instance : ToString Tenant := ⟨fun | .t1 => "tenant1" | .t2 => "tenant2"⟩
instance : ToString Res := ⟨fun | .doc => "doc" | .invoice => "invoice" | .user => "user" | .report => "report"⟩
instance : ToString Act := ⟨fun | .create => "Create" | .read => "Read" | .delete => "Delete"⟩

def Pat.show {α : Type} [ToString α] : Pat α → String
  | .any => "*"
  | .is x => toString x

def Key.show {T R A : Type} [ToString T] [ToString R] [ToString A] (k : Key T R A) : String :=
  s!"{k.tenant}-{k.res.show}:{k.act.show}"

def showPerms {T R A : Type} [ToString T] [ToString R] [ToString A] (p : Perms T R A) : List String :=
  p.map fun e => s!"{e.1.show}: {e.2}"`);
    md(r`‹instance : ToString Tenant› tells Lean how to write a tenant as text, which ‹s!"…"› uses: inside it, ‹{…}› is replaced by the text of the value. The two roles from the TypeScript:`);
    lean(r`def admin : Perms Tenant Res Act := [(⟨.t1, .any, .any⟩, true)]

def editor : Perms Tenant Res Act :=
  [(⟨.t1, .any, .any⟩, true), (⟨.t1, .is .user, .any⟩, false), (⟨.t1, .is .user, .is .read⟩, true)]

#eval showPerms admin
#eval showPerms editor`);
    md(r`‹⟨.t1, .any, .is .read⟩› builds a ‹Key› from its three fields in order, as ‹{ tenant := .t1, res := .any, act := .is .read }› would.`);
    md(r`One more thing about a key will matter: how specific it is. A part that names something counts 1 and a ‹*› counts 0, so a key with no ‹*› has rank 2 and ‹"tenant1-*:*"› has rank 0.`);
    lean(r`/-- How specific a part of a key is: a name 1, * 0. -/
def Pat.rank {α : Type} : Pat α → Nat
  | .any => 0
  | .is _ => 1`);
    sec("Exercises");
    lx(r`theorem rank_ok : Key.rank (⟨.t1, .any, .any⟩ : Key Tenant Res Act) = 0 ∧ Key.rank (⟨.t1, .is .doc, .any⟩ : Key Tenant Res Act) = 1 ∧ Key.rank (⟨.t2, .any, .is .read⟩ : Key Tenant Res Act) = 1 ∧ Key.rank (⟨.t1, .is .user, .is .read⟩ : Key Tenant Res Act) = 2 := by`, r`Define ‹Key.rank›: how specific a key is, the ranks of its resource and its action added.`, r`  decide`, [
      r`A key's parts are ‹k.res› and ‹k.act›, and ‹Pat.rank› gives each one's rank.`,
      r`‹def Key.rank {T R A : Type} (k : Key T R A) : Nat := k.res.rank + k.act.rank›`,
    ], { start: "  decide", def: { start: "def Key.rank {T R A : Type} (k : Key T R A) : Nat := sorry", solution: "def Key.rank {T R A : Type} (k : Key T R A) : Nat := k.res.rank + k.act.rank", forbid: [] } });
    lx(r`theorem invoices_ok : showPerms invoices = ["tenant2-invoice:*: true", "tenant2-invoice:Delete: false"] := by`, r`Write this role as a ‹Perms Tenant Res Act›, its entries in the same order: ‹{ "tenant2-invoice:*": true, "tenant2-invoice:Delete": false }›.`, r`  decide`, [
      r`Two entries, each a key and a value: ‹(⟨tenant, resource, action⟩, value)›.`,
      r`The first key is ‹⟨.t2, .is .invoice, .any⟩›.`,
    ], { start: "  decide", def: { start: "def invoices : Perms Tenant Res Act := sorry", solution: "def invoices : Perms Tenant Res Act :=\n  [(⟨.t2, .is .invoice, .any⟩, true), (⟨.t2, .is .invoice, .is .delete⟩, false)]", forbid: [] } });
    md(r`
> [!summary]
> Before modeling, write down what the code promises. A model keeps what the promises are about (here, what each key says) and leaves the rest out, as a decision: leaving out the strings showed a rule the code relies on and never checks, that no name contains ‹-›, ‹:› or ‹*›. Types that can hold only meaningful values (‹Pat›, ‹Key›) make the model's data what the code's data means.
`);
    md(r`Every promise is about what a set allows. The next lesson defines it.`);
  });

  add("02-meaning.chalk", "What a set allows", "A specification the code never wrote down: which keys apply to a request, the most specific deciding, a choice where two disagree, and a proof that the order of the keys does not matter.", ({ sec, md, lean, lx }) => {
    sec("What a set allows");
    md(r`
> [!goal]
> Define what a permission set allows, as a function, making the choices the code leaves open; then prove that the definition ignores what an object does not have, the order of its keys.
`);
    md(r`The code computes what a set allows in ‹expand›, but ‹expand› is one of the things whose promise we want to check. Taking it as the definition would make every theorem about it true by definition and worthless. A specification has to come from somewhere else: from what the people who write the roles mean by them.`);
    md(r`
> [!try]
> Look at ‹editor› from lesson 1: ‹"tenant1-*:*": true›, ‹"tenant1-user:*": false›, ‹"tenant1-user:Read": true›. May tenant1 delete a document? Delete a user? Read a user?
`);
    md(r`Yes, no, yes: everyone reads it the same way, because the more specific key wins. Written as rules:

1. A key **applies** to a request (a tenant doing an action to a resource) when its tenant is the request's, and each of its other parts is ‹*› or the request's name.
2. Of the keys that apply, the most specific decide: those of rank 2 if any apply, else those of rank 1, else rank 0.
3. When no key applies, the answer is no.`);
    md(r`From here on, definitions work for any types ‹T›, ‹R›, ‹A› of tenants, resources and actions, as long as names can be compared (‹DecidableEq›). ‹variable› says that once, for every definition after it:`);
    lean(r`variable {T R A : Type} [DecidableEq T] [DecidableEq R] [DecidableEq A]

/-- Whether a part of a key matches a name: * matches every one. -/
def Pat.hits {α : Type} [DecidableEq α] : Pat α → α → Bool
  | .any, _ => true
  | .is x, y => x == y

/-- Whether a key applies to a request: tenant t doing a to r. -/
def Key.covers (k : Key T R A) (t : T) (r : R) (a : A) : Bool :=
  k.tenant == t && k.res.hits r && k.act.hits a`);
    md(r`Rule 2 asks, rank by rank, what the keys that apply say. At one rank there may be none, which is no answer (‹none›), or some, and then they decide (‹some›):`);
    lean(r`/-- What the keys of rank n that apply to the request say: nothing, or a decision, in which one
    false wins. -/
def verdictAt (p : Perms T R A) (n : Nat) (t : T) (r : R) (a : A) : Option Bool :=
  let says := (p.filter fun e => e.1.covers t r a && e.1.rank == n).map (·.2)
  if says.isEmpty then none else some (says.all id)

/-- What a permission set allows: the most specific keys that apply decide, and a request no key
    applies to is refused. -/
def allows (p : Perms T R A) (t : T) (r : R) (a : A) : Bool :=
  match verdictAt p 2 t r a, verdictAt p 1 t r a, verdictAt p 0 t r a with
  | some v, _, _ => v
  | none, some v, _ => v
  | none, none, some v => v
  | none, none, none => false

#eval allows editor .t1 .doc .delete
#eval allows editor .t1 .user .delete
#eval allows editor .t1 .user .read
#eval allows editor .t2 .doc .read`);
    md(r`‹Option Bool› is ‹none› or ‹some b›: Lean's way of saying "maybe a value", where TypeScript would use ‹boolean | undefined›. The ‹match› in ‹allows› asks rank 2 first and takes the first rank with something to say. tenant2 gets nothing from a role that names only tenant1.`);
    sec("A question the code does not answer");
    md(r`Rule 2 assumed that the keys of one rank agree. A set can break that:

${tsFence(["const clash: Permissions = {", "  \"tenant1-doc:*\": true,      // everything on documents", "  \"tenant1-*:Delete\": false,  // no deleting anything", "};"])}

May tenant1 delete a document? Both keys apply and both have one ‹*›. The rules say nothing, and the people who wrote this role may not agree either. In the TypeScript, the answer depends on which key comes first in the object (lesson 8). The model cannot leave the question open: a function must give an answer.`);
    md(r`
> [!definition] Deny wins a tie
> When keys of the same rank apply and disagree, the answer is no. In ‹verdictAt›, ‹says.all id› is true only when every key at that rank says true.
`);
    lean(r`def clash : Perms Tenant Res Act := [(⟨.t1, .is .doc, .any⟩, true), (⟨.t1, .any, .is .delete⟩, false)]

#eval allows clash .t1 .doc .delete
#eval allows clash .t1 .doc .read`);
    md(r`
> [!note] A decision, not a discovery
> Another rule would do, a resource beating an action, say, as long as the code and the model make the same one. What matters is that the rule is written down where the team can see it, and that the code follows it. Denying is the usual choice for permissions: a mistake then hides a button rather than showing data.
`);
    sec("The order of the keys");
    md(r`Two objects with the same entries in another order are the same role. The model is a list, which has an order and can repeat an entry, so it is faithful only if ‹allows› ignores both. That is a theorem: two lists with the same members allow the same requests.`);
    lean(r`theorem sameMembers_all {β : Type} {l l' : List β} (h : ∀ x, x ∈ l ↔ x ∈ l') (f : β → Bool) :
    l.all f = l'.all f := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, h]

theorem sameMembers_isEmpty {β : Type} {l l' : List β} (h : ∀ x, x ∈ l ↔ x ∈ l') :
    l.isEmpty = l'.isEmpty := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.isEmpty_iff, List.eq_nil_iff_forall_not_mem, h]

/-- Neither the order of the entries matters nor an entry written twice: only which entries there are. -/
theorem allows_sameMembers {p q : Perms T R A} (h : ∀ e, e ∈ p ↔ e ∈ q) (t : T) (r : R) (a : A) :
    allows p t r a = allows q t r a := by
  have hv : ∀ n, verdictAt p n t r a = verdictAt q n t r a := by
    intro n
    have hs : ∀ v, v ∈ (p.filter fun e => e.1.covers t r a && e.1.rank == n).map (·.2) ↔
        v ∈ (q.filter fun e => e.1.covers t r a && e.1.rank == n).map (·.2) := by
      intro v
      simp only [List.mem_map, List.mem_filter, h]
    simp only [verdictAt, sameMembers_isEmpty hs, sameMembers_all hs]
  simp only [allows, hv]`);
    md(r`The proof works rank by rank. ‹verdictAt› looks at its list only through ‹isEmpty› and ‹all›, and both depend only on which members a list has (the two lemmas, each a statement about Booleans proved as an "if and only if" with ‹Bool.eq_iff_iff›). The lists ‹says› of ‹p› and ‹q› have the same members, because ‹p› and ‹q› do: ‹simp only [List.mem_map, List.mem_filter, h]› unfolds what it is to be a member and uses ‹h›.`);
    md(r`
> [!note] Why prove this
> A model that depended on the order of a list would be modeling something the object does not have, and its theorems would be about the wrong thing. This theorem is what lets every later lesson use a list for an object.
`);
    sec("Exercises");
    lx(r`theorem readOnly_ok : (resources.all fun r => actions.all fun a => allows readOnly .t1 r a == (a == .read && r != .user)) = true := by`, r`Define ‹readOnly›, a role for tenant1 that may read every resource except users, and do nothing else. The check tries every resource and action of the small world.`, r`  decide`, [
      r`Reading everything is one key with a ‹*›; what is not allowed needs nothing, as absent means no.`,
      r`Users are the exception. A key that names ‹user› is more specific than one that does not: ‹(⟨.t1, .is .user, .any⟩, false)›.`,
    ], { start: "  decide", def: { start: "def readOnly : Perms Tenant Res Act := sorry", solution: "def readOnly : Perms Tenant Res Act :=\n  [(⟨.t1, .any, .is .read⟩, true), (⟨.t1, .is .user, .any⟩, false)]", forbid: [] } });
    lx(r`theorem editor_user_create : allows editor .t1 .user .create = false := by`, r`Predict whether ‹editor› lets tenant1 create a user, then prove it.`, r`  decide`, [
      r`Which keys apply, and which of them are most specific?`,
      r`It is a statement about one request, which Lean can compute.`,
    ]);
    lx(r`theorem editor_reverse : allows editor.reverse .t1 .user .read = allows editor .t1 .user .read := by`, r`Prove that writing ‹editor›'s keys in the opposite order changes nothing, with ‹allows_sameMembers›, not by computing.`, r`  exact allows_sameMembers (fun e => List.mem_reverse) _ _ _`, [
      r`‹allows_sameMembers› needs ‹∀ e, e ∈ editor.reverse ↔ e ∈ editor›.`,
      r`‹List.mem_reverse› says exactly that: ‹exact allows_sameMembers (fun e => List.mem_reverse) _ _ _›.`,
    ]);
    md(r`
> [!summary]
> The code never said what a set allows, so the model had to: the keys that apply, the most specific deciding, and no when none applies. Writing it as a function forced a question nobody had asked, two equally specific keys disagreeing, and an answer to it (deny wins). Then a theorem checked that the model is faithful to what it models: like an object, a set's meaning ignores the order of its keys.
`);
    md(r`With ‹allows› defined, the next lesson asks what it guarantees.`);
  });

  add("03-properties.chalk", "What must be true", "The guarantees a permission system owes, in plain words and then as theorems: deny by default, tenant isolation, grants that only give, and a plausible statement that is false, refuted by a counterexample.", ({ sec, md, lean, lx }) => {
    sec("What must be true");
    md(r`
> [!goal]
> State the guarantees a permission system owes as theorems about the model, prove them, and refute a plausible one with a counterexample.
`);
    md(r`A model is worth having when it answers questions the code cannot answer about itself. Start in plain words, with what anyone would expect of a permission system:

1. An empty set allows nothing.
2. One tenant's keys change nothing for another tenant.
3. Adding a grant never takes anything away, and adding a deny never gives anything.
4. A deny of exactly one resource and action always wins.
5. A grant of everything on a resource lets you do every action on it.

Each is a statement about every set and every request, so tests can only sample it. Four of them are true.`);
    lean(r`theorem allows_nil (t : T) (r : R) (a : A) : allows ([] : Perms T R A) t r a = false := rfl`);
    md(r`The first holds by computing: with no entries, every rank says nothing. The others need to know what one more entry does to ‹verdictAt›. A **lemma** says it once, so that the theorems can use it: an entry that applies at rank ‹n› adds its value to what that rank said (‹getD true› reads "nothing" as true, so a lone entry decides by itself), and any other entry changes nothing.`);
    lean(r`theorem verdictAt_cons (e : Key T R A × Bool) (p : Perms T R A) (n : Nat) (t : T) (r : R) (a : A) :
    verdictAt (e :: p) n t r a =
      if e.1.covers t r a && e.1.rank == n then some (e.2 && (verdictAt p n t r a).getD true)
      else verdictAt p n t r a := by
  unfold verdictAt
  by_cases h : (e.1.covers t r a && e.1.rank == n) = true
  · simp only [List.filter_cons, h, ite_true, List.map_cons, List.isEmpty_cons, List.all_cons,
      Bool.false_eq_true, ite_false]
    generalize List.map _ (List.filter _ p) = l
    cases l <;> simp
  · simp only [List.filter_cons, h, Bool.false_eq_true, ite_false]`);
    md(r`‹by_cases h› splits on whether the entry applies at rank ‹n›. When it does, ‹generalize› names the rest of the list ‹says› as ‹l›, and ‹cases l› deals with it being empty or not.`);
    sec("Tenant isolation");
    md(r`The second statement is the one a customer's security review asks about. Entries for other tenants, put in front of a set, change nothing for tenant ‹t›:`);
    lean(r`/-- Tenant isolation: the entries of other tenants change nothing for tenant t. -/
theorem allows_append_other (p q : Perms T R A) (t : T) (hq : ∀ e ∈ q, e.1.tenant ≠ t) (r : R) (a : A) :
    allows (q ++ p) t r a = allows p t r a := by
  induction q with
  | nil => rfl
  | cons e q ih =>
    have he : e.1.covers t r a = false := by
      simp [Key.covers, hq e (by simp)]
    have hv : ∀ n, verdictAt (e :: (q ++ p)) n t r a = verdictAt (q ++ p) n t r a := by
      intro n; simp [verdictAt_cons, he]
    have := ih (fun e' h' => hq e' (by simp [h']))
    simp only [List.cons_append, allows, hv] at *
    exact this`);
    md(r`Induction on ‹q›: an entry of another tenant does not apply (‹he›), so by the lemma no rank changes (‹hv›), and the rest is the induction hypothesis. With ‹allows_sameMembers› from lesson 2, the other tenant's entries can be anywhere in the list, not only in front.`);
    sec("Grants only give");
    md(r`A key's rank is at most 2, which the proofs below use to go through the three ranks:`);
    lean(r`theorem Key.rank_le {T R A : Type} (k : Key T R A) : k.rank ≤ 2 := by
  cases k with
  | mk t r a => cases r <;> cases a <;> simp [Key.rank, Pat.rank]

/-- A grant never takes anything away. -/
theorem allows_cons_grant (k : Key T R A) (p : Perms T R A) (t : T) (r : R) (a : A)
    (h : allows p t r a = true) : allows ((k, true) :: p) t r a = true := by
  have hk := k.rank_le
  unfold allows at *
  simp only [verdictAt_cons]
  by_cases hc : k.covers t r a = true
  · have : k.rank = 0 ∨ k.rank = 1 ∨ k.rank = 2 := by omega
    rcases this with h0 | h1 | h2
    · simp only [hc, h0] at *; split at h <;> simp_all
    · simp only [hc, h1] at *; split at h <;> simp_all
    · simp only [hc, h2] at *; split at h <;> simp_all
  · simp_all`);
    md(r`If the new key does not apply, nothing changes. If it does, it is at rank 0, 1 or 2 (‹rcases› takes the three cases of the ‹∨› apart), and in each case ‹split at h› goes through the ranks ‹allows› asked before the new key, and ‹simp_all› finishes. You need not follow each step to use the theorem; the exercises have one shaped like it.`);
    sec("A plausible statement that is false");
    md(r`The fifth statement: a grant of everything on ‹doc› lets you do every action on ‹doc›. It sounds like what ‹"tenant1-doc:*": true› means. But ‹clash› from lesson 2 has that key and denies deleting a document, because ‹"tenant1-*:Delete": false› is just as specific and deny wins the tie. A false statement about every set is refuted by one set, a **counterexample**:`);
    lean(r`example : ∃ p : Perms Tenant Res Act, (⟨.t1, .is .doc, .any⟩, true) ∈ p ∧ allows p .t1 .doc .delete = false :=
  ⟨clash, by decide, by decide⟩`);
    md(r`
> [!mistake]
> Someone who believes statement 5 writes tests for row grants on their own, and every test passes; the statement is only wrong in combination with a column deny, a case the person who believes it does not think to try. A statement written down is something to try to break, and the model gives the counterexample in a line.
`);
    sec("Exercises");
    lx(r`theorem allows_cons_exact_deny (p : Perms T R A) (t : T) (r : R) (a : A) : allows ((⟨t, .is r, .is a⟩, false) :: p) t r a = false := by`, r`Prove statement 4: a deny of exactly the request's resource and action wins, whatever else the set says.`, r`  simp [allows, verdictAt_cons, Key.covers, Pat.hits, Key.rank, Pat.rank]`, [
      r`The new key applies, and it has rank 2, so it decides at the first rank ‹allows› asks.`,
      r`‹simp› with the definitions and the lemma does it: ‹simp [allows, verdictAt_cons, Key.covers, Pat.hits, Key.rank, Pat.rank]›.`,
    ]);
    lx(r`theorem allows_of_cons_deny (k : Key T R A) (p : Perms T R A) (t : T) (r : R) (a : A) (h : allows ((k, false) :: p) t r a = true) : allows p t r a = true := by`, r`Prove the other half of statement 3: a deny never gives anything. If the set with the deny allows a request, the set without it did already.`, r`  have hk := k.rank_le
  unfold allows at *
  simp only [verdictAt_cons] at h
  by_cases hc : k.covers t r a = true
  · have : k.rank = 0 ∨ k.rank = 1 ∨ k.rank = 2 := by omega
    rcases this with h0 | h1 | h2
    · simp only [hc, h0] at *; split <;> simp_all
    · simp only [hc, h1] at *; split <;> simp_all
    · simp only [hc, h2] at *; split <;> simp_all
  · simp_all`, [
      r`Follow ‹allows_cons_grant›. This time the lemma rewrites the hypothesis: ‹simp only [verdictAt_cons] at h›.`,
      r`In each of the three cases, the ranks to go through are those of the goal, ‹allows p›: ‹split <;> simp_all›.`,
    ], { start: "  have hk := k.rank_le\n  unfold allows at *\n  simp only [verdictAt_cons] at h\n  sorry" });
    lx(r`theorem not_row_grant : ¬ ∀ p : Perms Tenant Res Act, (⟨.t1, .is .doc, .any⟩, true) ∈ p → allows p .t1 .doc .delete = true := by`, r`Prove that statement 5 is false, with ‹clash› as the counterexample.`, r`  intro h
  have := h clash (by decide)
  revert this
  decide`, [
      r`‹¬ S› is "if ‹S›, then a contradiction": ‹intro h› gives you ‹h : ∀ p, …›.`,
      r`Use ‹h› on ‹clash›: ‹have := h clash (by decide)› says ‹allows clash .t1 .doc .delete = true›, which is false.`,
      r`‹revert this› puts it back in the goal as ‹… = true → False›, which ‹decide› computes.`,
    ]);
    md(r`
> [!summary]
> The guarantees, in plain words first and then as theorems about every set: deny by default, tenant isolation, grants that only give and denies that only take. A lemma about one more entry carried the proofs. One plausible guarantee was false, and a counterexample showed it: a statement about every input is something to try to break before trusting.
`);
    md(r`These are guarantees of the meaning. The next lessons hold the code's operations to it, starting with expansion.`);
  });

  add("04-expansion.chalk", "Expansion and its universe", "What expanding a set should compute, a proof that it keeps the meaning for the names the frontend knows, and what that hypothesis costs: a resource added later is not in the expanded set.", ({ sec, md, lean, lx }) => {
    sec("Expansion and its universe");
    md(r`
> [!goal]
> Specify what expanding a set computes, prove that it keeps what the set allows, and read the theorem's hypotheses for what it does not promise.
`);
    md(r`Expanding replaces each ‹*› by every name it stands for. A ‹*› stands for every resource, and the code can only write out the resources it knows, its **universe**:

${tsFence([...UNIVERSE_TS, "", ...EXPAND_TS])}`);
    md(r`Two things to model: what ‹expand› should compute, and the loop that computes it. This lesson does the first and proves it keeps the meaning. The capstone, lesson 8, models the loop step for step and compares the two, which is how a model checks code: a specification, then the code against it.`);
    md(r`What it should compute is a key for every tenant, resource and action of the universe, with what the set says of it:`);
    lean(r`/-- Every key written out in full, for the tenants, resources and actions given, each with what the
    set allows. -/
def expand (p : Perms T R A) (ts : List T) (rs : List R) (as : List A) : Perms T R A :=
  ts.flatMap fun t => rs.flatMap fun r => as.map fun a => (⟨t, .is r, .is a⟩, allows p t r a)

#eval showPerms (expand admin [.t1] resources actions)
#eval (expand admin [.t1] resources actions).length`);
    md(r`‹List.flatMap› applies a function that gives a list to each element and joins the lists: one list per tenant, of one list per resource, of a key per action. Twelve keys for one tenant.`);
    sec("Expansion keeps the meaning");
    md(r`The theorem: for a tenant, resource and action of the universe, the expanded set allows what the original did. The expanded set's keys all have rank 2, and the ones that apply to the request all carry the same value, ‹allows p t r a›; a lemma says that a non-empty list of one value has that value as its ‹all›:`);
    lean(r`theorem all_id_of_forall {l : List Bool} {v : Bool} (hne : l ≠ []) (h : ∀ x ∈ l, x = v) :
    l.all id = v := by
  cases v
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hne
    have := h x hx
    apply Bool.eq_false_iff.mpr
    intro hall
    have := (List.all_eq_true.mp hall) x hx
    simp_all
  · exact List.all_eq_true.mpr (fun x hx => by simp [h x hx])

/-- Inside the universe, the expanded set allows what the original did. -/
theorem allows_expand (p : Perms T R A) (ts : List T) (rs : List R) (as : List A)
    (t : T) (r : R) (a : A) (ht : t ∈ ts) (hr : r ∈ rs) (ha : a ∈ as) :
    allows (expand p ts rs as) t r a = allows p t r a := by
  have h2 : verdictAt (expand p ts rs as) 2 t r a = some (allows p t r a) := by
    simp only [verdictAt]
    have hmem : ∀ x ∈ ((expand p ts rs as).filter fun e => e.1.covers t r a && e.1.rank == 2).map (·.2),
        x = allows p t r a := by
      intro x hx
      simp only [expand, List.mem_map, List.mem_filter, List.mem_flatMap] at hx
      obtain ⟨e, ⟨⟨t', _, r', _, a', _, rfl⟩, hc⟩, rfl⟩ := hx
      simp [Key.covers, Pat.hits] at hc
      obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, -⟩ := hc
      rfl
    have hne : ((expand p ts rs as).filter fun e => e.1.covers t r a && e.1.rank == 2).map (·.2) ≠ [] := by
      apply List.ne_nil_of_mem (a := allows p t r a)
      simp only [expand, List.mem_map, List.mem_filter, List.mem_flatMap]
      exact ⟨_, ⟨⟨t, ht, r, hr, a, ha, rfl⟩, by simp [Key.covers, Pat.hits, Key.rank, Pat.rank]⟩, rfl⟩
    have : (((expand p ts rs as).filter fun e => e.1.covers t r a && e.1.rank == 2).map (·.2)).isEmpty = false := by
      simpa using hne
    simp only [this, Bool.false_eq_true, ite_false, all_id_of_forall hne hmem]
  simp only [allows, h2]`);
    md(r`Rank 2 decides, so the proof only needs ‹verdictAt› at rank 2 (‹h2›): every value there is ‹allows p t r a› (‹hmem›: a key of the expanded set that applies is the request's own), and there is one (‹hne›: the request's key is in the set, because ‹t›, ‹r› and ‹a› are in the universe). ‹obtain ⟨…, rfl⟩› takes a hypothesis apart and substitutes each equation as it goes.`);
    sec("Outside the universe");
    md(r`Every theorem's hypotheses are worth reading as cases where it promises nothing. Here: ‹t ∈ ts›, ‹r ∈ rs›, ‹a ∈ as›. Next month the app gets a fifth resource, ‹audit›:`);
    lean(r`inductive Res' where
  | doc | invoice | user | report | audit
  deriving Repr, DecidableEq

/-- The wildcard allows the new resource. -/
example : allows [(⟨Tenant.t1, (.any : Pat Res'), (.any : Pat Act)⟩, true)] .t1 .audit .read = true := by decide

/-- The set expanded before it existed does not. -/
example : allows (expand [(⟨Tenant.t1, (.any : Pat Res'), (.any : Pat Act)⟩, true)] [.t1] [.doc, .invoice, .user, .report] actions)
    .t1 .audit .read = false := by decide`);
    md(r`
> [!mistake]
> ‹"tenant1-*:*": true› is a promise about every resource, including the ones added next month. Its expansion is a promise about the four that existed when it was made. A system that stores expanded sets quietly takes the new resource away from every administrator, and a system that expands on the server must expand again whenever the universe changes. The theorem was right; it was the hypothesis ‹r ∈ rs› that said so.
`);
    sec("Exercises");
    lx(r`theorem allows_expand_outside (p : Perms T R A) (ts : List T) (rs : List R) (as : List A) (t : T) (r : R) (a : A) (hr : r ∉ rs) : allows (expand p ts rs as) t r a = false := by`, r`Prove what the example showed, for every set: for a resource outside the universe, the expanded set allows nothing.`, r`  have none : ∀ n, verdictAt (expand p ts rs as) n t r a = none := by
    intro n
    have : ((expand p ts rs as).filter fun e => e.1.covers t r a && e.1.rank == n) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e he
      simp only [expand, List.mem_filter, List.mem_flatMap, List.mem_map] at he
      obtain ⟨⟨t', _, r', hr', a', _, rfl⟩, hc⟩ := he
      simp [Key.covers, Pat.hits] at hc
      exact hr (hc.1.1.2 ▸ hr')
    simp [verdictAt, this]
  simp [allows, none]`, [
      r`No key of the expanded set applies: each names a resource ‹r'› of ‹rs›, and applying needs ‹r' = r›. So every rank says ‹none›.`,
      r`The keys that apply form an empty list: prove it with ‹List.eq_nil_iff_forall_not_mem.mpr›, taking an ‹e› in it apart as ‹allows_expand› did.`,
      r`The contradiction is ‹hr : r ∉ rs› against ‹hr' : r' ∈ rs› and ‹r' = r›; ‹▸› rewrites a proof with an equation: ‹hr (h ▸ hr')›.`,
    ], { start: "  have none : ∀ n, verdictAt (expand p ts rs as) n t r a = none := by\n    sorry\n  simp [allows, none]" });
    lx(r`theorem expand_editor_size : (expand editor tenants resources actions).length = 24 := by`, r`How many keys does ‹editor› expand to, over both tenants? Predict, then prove the statement (and change the number if your prediction was wrong).`, r`  decide`, [
      r`One key per tenant, resource and action of the universe, whatever the set says.`,
    ]);
    md(r`
> [!summary]
> Expansion is specified by what it should compute, every key of the universe with what the set allows, and proved to keep the meaning for every tenant, resource and action of the universe. The hypotheses mark what it does not promise: a resource added later is not in the expanded set, though the wildcard it came from allowed it.
`);
    md(r`Expanded sets are large. The next lesson makes them small again.`);
  });

  add("05-compression.chalk", "Compression without loss", "What a set of grants means, the compression that goes over the wire, a proof that it loses nothing on the universe, and why “as small as possible” has to say smallest among what.", ({ sec, md, lean, lx }) => {
    sec("Compression without loss");
    md(r`
> [!goal]
> Model the compression that goes to the browser, and prove it loses no information on the universe.
`);
    md(r`The expanded set has a key for every tenant, resource and action. Before it goes over the wire, the code puts the wildcards back, as few keys as it can:

${tsFence(COMPRESS_TS)}`);
    md(r`It writes only grants. A row (‹"tenant1-doc:*"›) when every action on a resource is allowed, a column (‹"tenant1-*:Read"›) when an action is allowed on every resource, ‹"tenant1-*:*"› when everything is, and single keys for what is left. Anything absent is a no.`);
    sec("What a set of grants means");
    md(r`With only grants, there is no deny to win a tie, and the ranks stop mattering: a set of grants allows a request exactly when some key applies to it. That is ‹can›'s view of a set in the frontend, and it is worth proving once, since compression's proof rests on it.`);
    lean(r`/-- Every value in the set is true: a set of grants. -/
def grantsOnly (p : Perms T R A) : Prop := ∀ e ∈ p, e.2 = true

theorem verdictAt_grants {p : Perms T R A} (hp : grantsOnly p) (n : Nat) (t : T) (r : R) (a : A) :
    verdictAt p n t r a = if p.any (fun e => e.1.covers t r a && e.1.rank == n) then some true else none := by
  simp only [verdictAt]
  by_cases h : p.any (fun e => e.1.covers t r a && e.1.rank == n) = true
  · obtain ⟨e, he, hc⟩ := List.any_eq_true.mp h
    have hne : ((p.filter fun e => e.1.covers t r a && e.1.rank == n).map (·.2)) ≠ [] :=
      List.ne_nil_of_mem (List.mem_map_of_mem (List.mem_filter.mpr ⟨he, hc⟩))
    have hall : ∀ x ∈ ((p.filter fun e => e.1.covers t r a && e.1.rank == n).map (·.2)), x = true := by
      intro x hx
      obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
      exact hp e' (List.mem_filter.mp he').1
    have : ((p.filter fun e => e.1.covers t r a && e.1.rank == n).map (·.2)).isEmpty = false := by
      simpa using hne
    simp only [this, Bool.false_eq_true, ite_false, h, ite_true, all_id_of_forall hne hall]
  · have : (p.filter fun e => e.1.covers t r a && e.1.rank == n) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro e he
      exact h (List.any_eq_true.mpr ⟨e, (List.mem_filter.mp he).1, (List.mem_filter.mp he).2⟩)
    simp [this, h]

/-- In a set of grants, a request is allowed when some key applies to it. -/
theorem allows_grants {p : Perms T R A} (hp : grantsOnly p) (t : T) (r : R) (a : A) :
    allows p t r a = p.any (fun e => e.1.covers t r a) := by
  have hrank : ∀ e : Key T R A × Bool, e.1.covers t r a = true →
      e.1.rank = 0 ∨ e.1.rank = 1 ∨ e.1.rank = 2 := by
    intro e _; have := e.1.rank_le; omega
  simp only [allows, verdictAt_grants hp]
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    split at h <;> (try split at h) <;> simp_all <;> grind
  · intro h
    obtain ⟨e, he, hc⟩ := List.any_eq_true.mp h
    rcases hrank e hc with h0 | h1 | h2
    · split <;> (try split) <;> simp_all <;> grind
    · split <;> (try split) <;> simp_all <;> grind
    · split <;> (try split) <;> simp_all <;> grind`);
    md(r`‹grantsOnly› is a ‹Prop›, a statement, rather than a ‹Bool›: it is used in hypotheses, not computed. ‹grind› is a tactic that collects the facts in sight and searches for a contradiction or a proof among them; here it finishes the cases ‹split› leaves.`);
    sec("Compression, modeled");
    md(r`The model follows the code. ‹g r a› is what the set allows the tenant; ‹missing› finds a cell it does not allow, if there is one, which is how the model asks the code's question "is everything allowed?" (the answer is yes when nothing is missing):`);
    lean(r`/-- Whether every action on r is allowed. -/
def fullRow (g : R → A → Bool) (as : List A) (r : R) : Bool := as.all (g r)
/-- Whether a is allowed on every resource. -/
def fullCol (g : R → A → Bool) (rs : List R) (a : A) : Bool := rs.all (g · a)

/-- A cell that is not allowed, if there is one. -/
def missing (g : R → A → Bool) (rs : List R) (as : List A) : Option (R × A) :=
  (rs.flatMap fun r => as.map fun a => (r, a)).find? fun c => !g c.1 c.2

/-- Tenant t's keys: everything at once if it can, else whole rows, whole columns, and the cells
    left over. -/
def compressFor (g : R → A → Bool) (t : T) (rs : List R) (as : List A) : List (Key T R A) :=
  if rs.isEmpty || as.isEmpty then [] else
  match missing g rs as with
  | none => [⟨t, .any, .any⟩]
  | some _ =>
    (rs.filter (fullRow g as)).map (fun r => ⟨t, .is r, .any⟩)
    ++ (as.filter (fullCol g rs)).map (fun a => ⟨t, .any, .is a⟩)
    ++ (rs.filter (fun r => !fullRow g as r)).flatMap (fun r =>
          (as.filter (fun a => g r a && !fullCol g rs a)).map (fun a => ⟨t, .is r, .is a⟩))

/-- The set sent to the browser: each tenant's keys, as grants. -/
def compress (p : Perms T R A) (ts : List T) (rs : List R) (as : List A) : Perms T R A :=
  (ts.flatMap fun t => compressFor (allows p t) t rs as).map (·, true)

#eval showPerms (compress admin tenants resources actions)
#eval showPerms (compress editor tenants resources actions)`);
    md(r`The model compresses ‹p› directly, reading it through ‹allows p t›; the code compresses the expanded set, which lesson 4 proved means the same on the universe. ‹admin› comes back as one key. ‹editor› comes back as four: every action on documents, invoices and reports, and reading on everything, users included.`);
    sec("Smallest among what?");
    md(r`The code promises the result is as small as possible. Try a role with a deny:`);
    lean(r`def blocked : Perms Tenant Res Act := [(⟨.t1, .any, .any⟩, true), (⟨.t1, .is .doc, .is .delete⟩, false)]

#eval showPerms (compress blocked tenants resources actions)`);
    md(r`
> [!mistake]
> Two keys went in and five came out. ‹blocked› says the same thing in two keys, using a deny, which compression never writes. "As small as possible" is true only as "as small as any set of *grants*", and the frontend's ‹can› depends on that (lesson 7). An unqualified promise is often true of a smaller class than it says; the model makes you name the class.
`);
    md(r`The next lesson proves the qualified promise. This one proves the other: nothing is lost.`);
    sec("Nothing is lost");
    lean(r`theorem missing_none {R A : Type} {g : R → A → Bool} {rs : List R} {as : List A} (h : missing g rs as = none) :
    ∀ r ∈ rs, ∀ a ∈ as, g r a = true := by
  intro r hr a ha
  have := List.find?_eq_none.mp h (r, a) (List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨a, ha, rfl⟩⟩)
  simpa using this

theorem missing_some {R A : Type} {g : R → A → Bool} {rs : List R} {as : List A} {c : R × A}
    (h : missing g rs as = some c) : c.1 ∈ rs ∧ c.2 ∈ as ∧ g c.1 c.2 = false := by
  have hm := List.mem_of_find?_eq_some h
  have hp := List.find?_some h
  obtain ⟨r, hr, hc⟩ := List.mem_flatMap.mp hm
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
  simp_all

/-- Tenant t's keys reach exactly what g allows. -/
theorem compressFor_covers (g : R → A → Bool) (t : T) (rs : List R) (as : List A)
    (r : R) (a : A) (hr : r ∈ rs) (ha : a ∈ as) :
    (compressFor g t rs as).any (fun k => k.covers t r a) = g r a := by
  have hrs : rs.isEmpty = false := by cases rs <;> simp_all
  have has : as.isEmpty = false := by cases as <;> simp_all
  apply Bool.eq_iff_iff.mpr
  simp only [compressFor, hrs, has, Bool.or_false, Bool.false_eq_true, ite_false]
  split
  · rename_i hm
    simp [Key.covers, Pat.hits, missing_none hm r hr a ha]
  · simp only [List.any_append, List.any_map, Bool.or_eq_true, List.any_eq_true, List.mem_filter,
      List.mem_flatMap, List.mem_map, Function.comp]
    constructor
    · rintro ((⟨r', ⟨hr', hf⟩, hc⟩ | ⟨a', ⟨ha', hf⟩, hc⟩) | ⟨k, ⟨r', ⟨hr', _⟩, a', ⟨ha', hg⟩, rfl⟩, hc⟩)
      · simp [Key.covers, Pat.hits] at hc; subst hc
        exact List.all_eq_true.mp hf a ha
      · simp [Key.covers, Pat.hits] at hc; subst hc
        exact List.all_eq_true.mp hf r hr
      · simp [Key.covers, Pat.hits] at hc; obtain ⟨rfl, rfl⟩ := hc
        simp at hg; exact hg.1
    · intro hg
      by_cases hfr : fullRow g as r = true
      · exact Or.inl (Or.inl ⟨r, ⟨hr, hfr⟩, by simp [Key.covers, Pat.hits]⟩)
      by_cases hfc : fullCol g rs a = true
      · exact Or.inl (Or.inr ⟨a, ⟨ha, hfc⟩, by simp [Key.covers, Pat.hits]⟩)
      · exact Or.inr ⟨⟨t, .is r, .is a⟩, ⟨r, ⟨hr, by simpa using hfr⟩, a, ⟨ha, by simp_all⟩, rfl⟩,
          by simp [Key.covers, Pat.hits]⟩

theorem compressFor_tenant {T R A : Type} {g : R → A → Bool} {t : T} {rs : List R} {as : List A} {k : Key T R A}
    (h : k ∈ compressFor g t rs as) : k.tenant = t := by
  simp only [compressFor] at h
  split at h
  · simp at h
  · split at h
    · simp at h; subst h; rfl
    · simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap] at h
      rcases h with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl⟩ <;> rfl

theorem compress_grants (p : Perms T R A) (ts : List T) (rs : List R) (as : List A) :
    grantsOnly (compress p ts rs as) := by
  intro e he
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp he
  rfl

/-- Nothing is lost: inside the universe, the compressed set allows what the original did. -/
theorem allows_compress (p : Perms T R A) (ts : List T) (rs : List R) (as : List A)
    (t : T) (r : R) (a : A) (ht : t ∈ ts) (hr : r ∈ rs) (ha : a ∈ as) :
    allows (compress p ts rs as) t r a = allows p t r a := by
  rw [allows_grants (compress_grants p ts rs as), ← compressFor_covers (allows p t) t rs as r a hr ha]
  apply Bool.eq_iff_iff.mpr
  simp only [compress, List.any_map, List.any_eq_true, List.mem_flatMap, Function.comp]
  constructor
  · rintro ⟨k, ⟨t', _, hk⟩, hc⟩
    have : t' = t := by
      have := compressFor_tenant hk
      simp [Key.covers] at hc; rw [← this]; exact hc.1.1
    subst this
    exact ⟨k, hk, hc⟩
  · rintro ⟨k, hk, hc⟩
    exact ⟨k, ⟨t, ht, hk⟩, hc⟩`);
    md(r`The heart is ‹compressFor_covers›, case by case as the code is. When nothing is missing, ‹*:*› reaches everything, and everything is allowed. Otherwise, a key that reaches the request is a full row, a full column or the request's own cell, and each says the request is allowed; the other way, an allowed request is in a full row, or a full column, or else it is a cell left over, which has a key of its own. ‹allows_compress› puts it together: compression writes only grants, so ‹allows_grants› applies, and the keys that reach tenant ‹t›'s requests are ‹t›'s own (‹compressFor_tenant›).`);
    sec("Exercises");
    lx(r`theorem allows_pipeline (p : Perms T R A) (ts : List T) (rs : List R) (as : List A) (t : T) (r : R) (a : A) (ht : t ∈ ts) (hr : r ∈ rs) (ha : a ∈ as) : allows (compress (expand p ts rs as) ts rs as) t r a = allows p t r a := by`, r`The code compresses the *expanded* set. Prove that the two steps together lose nothing on the universe.`, r`  rw [allows_compress _ ts rs as t r a ht hr ha, allows_expand p ts rs as t r a ht hr ha]`, [
      r`Two theorems, one per step: ‹allows_compress›, then ‹allows_expand›.`,
      r`‹rw [allows_compress _ ts rs as t r a ht hr ha]› turns the left side into ‹allows (expand p ts rs as) t r a›.`,
    ]);
    lx(r`theorem compress_admin : compress admin tenants resources actions = [(⟨.t1, .any, .any⟩, true)] := by`, r`Prove that full access to a tenant compresses back to one key.`, r`  decide`, [r`A statement about one value, which Lean can compute.`]);
    lx(r`theorem compress_blocked_size : (compress blocked tenants resources actions).length = 5 := by`, r`Prove that compression gives five keys for ‹blocked›, the two-key role with a deny.`, r`  decide`, [r`Compute it.`]);
    md(r`
> [!summary]
> A set of grants allows a request exactly when some key applies to it, which is all the frontend's check looks at. Compression, modeled after the code, is proved to lose nothing on the universe, and so is the code's pipeline, expansion then compression. "As small as possible" needed a qualifier: a deny can say in two keys what takes five grants.
`);
    md(r`The next lesson proves the qualified promise: no set of grants that means the same is smaller.`);
  });

  add("06-minimal.chalk", "As small as it can be", "What “minimal” has to mean, why the universe must have no repeats, and the proof: every key compression writes is paid for by a different key of any other set of grants that means the same.", ({ sec, md, lean, lx }) => {
    sec("As small as it can be");
    md(r`
> [!goal]
> State precisely what "the compressed set is as small as it can be" means, and prove it.
`);
    md(r`Lesson 5 found the class: sets of grants. The promise, made precise: if ‹q› is any set of grants that allows the same requests as ‹p› on the universe, then ‹compress p› has no more keys than ‹q›. Written in Lean, it is the theorem this lesson ends on:

‹‹‹lean
theorem compress_minimal (p q : Perms T R A) (ts : List T) (rs : List R) (as : List A)
    (hts : ts.Nodup) (hrs : rs.Nodup) (has : as.Nodup) (hq : grantsOnly q)
    (agree : ∀ t ∈ ts, ∀ r ∈ rs, ∀ a ∈ as, allows q t r a = allows p t r a) :
    (compress p ts rs as).length ≤ q.length
‹‹‹

It has a hypothesis the code never mentions: ‹ts.Nodup›, ‹rs.Nodup›, ‹as.Nodup›, the universe lists name nothing twice.`.replace(/‹‹‹/g, "```"));
    lean(r`#eval showPerms (compress editor tenants [.doc, .invoice, .doc, .user, .report] actions)`);
    md(r`With ‹doc› listed twice, ‹"tenant1-doc:*"› is written twice: the code writes ‹out[key]› twice, harmlessly, but a list keeps both. Where the universe comes from (a config file, a database query with a join) decides whether this hypothesis holds, and the theorem says it matters.`);
    sec("The argument");
    md(r`Fix a tenant whose cells are not all allowed (otherwise compression writes one key, and ‹q› has at least one). Let $(r_0, a_0)$ be a cell that is not allowed, the one ‹missing› finds. No key of ‹q› applies to it, so ‹q› has no ‹*:*› key, no column key for $a_0$ and no row key for $r_0$. Now take each kind of key compression writes, and find a key of ‹q› that must be there:

- **A full row** $r$, ‹"t-r:*"›. The cell $(r, a_0)$ is allowed, so some key of ‹q› applies to it. Not one with resource ‹*›: it would apply to $(r_0, a_0)$ too. So it is ‹"t-r:*"› or ‹"t-r:a₀"›.
- **A full column** $a$, ‹"t-*:a"›. Likewise, the cell $(r_0, a)$: the key of ‹q› is ‹"t-*:a"› or ‹"t-r₀:a"›.
- **A cell left over**, $(r, a)$, in no full row and no full column. A key of ‹q› applies to it. If its resource were ‹*›, column $a$ would be full; if its action were ‹*›, row $r$ would be full. So it is ‹"t-r:a"› itself.

Each key compression writes has a key of ‹q› that pays for it, and no key of ‹q› pays for two: ‹"t-r:a₀"› pays for row $r$ (its row is full), ‹"t-r₀:a"› for column $a$ (row $r_0$ is not full), and any other cell key for itself. The function that says which key a key of ‹q› pays for is ‹charge›. If every key compression writes is the charge of some key of ‹q›, and compression writes no key twice, it writes at most as many keys as ‹q› has.`);
    md(r`
> [!definition] Counting by paying
> To show a list is no longer than another, find for each of its elements one of the other's that pays for it, no one paying twice. In Lean: a list without repeats whose members are all in a second list is no longer than it. That is ‹length_le_of_subset›.
`);
    lean(r`/-- A list without repeats is no longer than any list holding all its members. -/
theorem length_le_of_subset {α : Type} [DecidableEq α] {l m : List α} (hl : l.Nodup)
    (h : ∀ x ∈ l, x ∈ m) : l.length ≤ m.length := by
  induction l generalizing m with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hnx, hxs⟩ := List.nodup_cons.mp hl
    have hx : x ∈ m := h x (by simp)
    have hle : xs.length ≤ (m.erase x).length :=
      ih hxs fun y hy => (List.mem_erase_of_ne (by rintro rfl; exact hnx hy)).mpr (h y (by simp [hy]))
    rw [List.length_erase_of_mem hx] at hle
    have := List.length_pos_of_mem hx
    simp only [List.length_cons]
    omega`);
    md(r`Induction on ‹l›, for every ‹m› (‹generalizing m›): ‹x› is in ‹m›; the rest of ‹l› has no ‹x›, so it is in ‹m› with ‹x› removed (‹m.erase x›), one shorter. Then the charge:`);
    lean(r`/-- In a set of grants, a key that applies to a request allows it. -/
theorem allows_of_covers {q : Perms T R A} (hq : grantsOnly q) {e : Key T R A × Bool} (he : e ∈ q)
    {t : T} {r : R} {a : A} (hc : e.1.covers t r a = true) : allows q t r a = true := by
  rw [allows_grants hq]
  exact List.any_eq_true.mpr ⟨e, he, hc⟩

/-- Which of compressFor's keys a grant k of another set pays for. -/
def charge (g : R → A → Bool) (rs : List R) (as : List A) (k : Key T R A) : Key T R A :=
  match missing g rs as with
  | none => ⟨k.tenant, .any, .any⟩
  | some (r₀, a₀) =>
    match k.res, k.act with
    | .is r, .is a =>
      if fullRow g as r && a == a₀ then ⟨k.tenant, .is r, .any⟩
      else if fullCol g rs a && r == r₀ then ⟨k.tenant, .any, .is a⟩
      else k
    | _, _ => k`);
    md(r`The proof that every key compression writes is paid for follows the argument's three cases; each ‹cases› on a key's resource and action rules out the shapes the argument ruled out, with ‹allowed› (what a key of ‹q› allows, ‹g› allows) and the missing cell. It is long because there are many shapes, not because any step is hard: read the comments and one case.`);
    lean(r`/-- Every key compressFor writes is paid for by a grant of any set of grants that means the same. -/
theorem compressFor_paid (g : R → A → Bool) (t : T) (rs : List R) (as : List A)
    (q : Perms T R A) (hq : grantsOnly q) (agree : ∀ r ∈ rs, ∀ a ∈ as, allows q t r a = g r a)
    (c : Key T R A) (hc : c ∈ compressFor g t rs as) :
    ∃ e ∈ q, e.1.tenant = t ∧ charge g rs as e.1 = c := by
  -- a grant of q that applies to an allowed cell of the universe
  have grant : ∀ r ∈ rs, ∀ a ∈ as, g r a = true →
      ∃ e ∈ q, e.1.tenant = t ∧ e.1.res.hits r = true ∧ e.1.act.hits a = true := by
    intro r hr a ha hg
    rw [← agree r hr a ha, allows_grants hq] at hg
    obtain ⟨e, he, hc⟩ := List.any_eq_true.mp hg
    simp only [Key.covers, Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨e, he, hc.1.1, hc.1.2, hc.2⟩
  -- and what such a grant allows, g allows
  have allowed : ∀ e ∈ q, e.1.tenant = t → ∀ r ∈ rs, ∀ a ∈ as,
      e.1.res.hits r = true → e.1.act.hits a = true → g r a = true := by
    intro e he het r hr a ha h1 h2
    rw [← agree r hr a ha]
    exact allows_of_covers hq he (by simp [Key.covers, het, h1, h2])
  simp only [compressFor] at hc
  split at hc
  · simp at hc
  · rename_i hne
    have hrs : rs ≠ [] := by intro h; simp [h] at hne
    have has : as ≠ [] := by intro h; simp [h] at hne
    split at hc
    · -- everything allowed: one key, *:*, paid for by any grant of the tenant
      rename_i hm
      simp only [List.mem_singleton] at hc; subst hc
      obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil rs hrs
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil as has
      obtain ⟨e, he, het, -, -⟩ := grant r hr a ha (missing_none hm r hr a ha)
      exact ⟨e, he, het, by simp [charge, hm, het]⟩
    · -- (r₀, a₀) is not allowed
      rename_i c₀ hm
      obtain ⟨r₀, a₀⟩ := c₀
      obtain ⟨hr₀, ha₀, hg₀⟩ := missing_some hm
      simp only at hr₀ ha₀ hg₀
      have hfr₀ : fullRow g as r₀ = false := by
        apply Bool.eq_false_iff.mpr; intro h
        have := List.all_eq_true.mp h a₀ ha₀; simp_all
      simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_flatMap] at hc
      rcases hc with (⟨r, ⟨hr, hfr⟩, rfl⟩ | ⟨a, ⟨ha, hfc⟩, rfl⟩) | ⟨r, ⟨hr, hfr⟩, a, ⟨ha, hga⟩, rfl⟩
      · -- a full row r: the grant that allows (r, a₀)
        obtain ⟨⟨⟨t', res, act⟩, v⟩, he, het, h1, h2⟩ := grant r hr a₀ ha₀ (List.all_eq_true.mp hfr a₀ ha₀)
        simp only at het h1 h2; subst het
        refine ⟨_, he, rfl, ?_⟩
        cases res with
        | any =>
          have := allowed _ he rfl r₀ hr₀ a₀ ha₀ rfl h2
          simp_all
        | is r' =>
          simp only [Pat.hits, beq_iff_eq] at h1; subst h1
          cases act with
          | any => simp [charge, hm]
          | is a' =>
            simp only [Pat.hits, beq_iff_eq] at h2; subst h2
            simp [charge, hm, hfr]
      · -- a full column a: the grant that allows (r₀, a)
        obtain ⟨⟨⟨t', res, act⟩, v⟩, he, het, h1, h2⟩ := grant r₀ hr₀ a ha (List.all_eq_true.mp hfc r₀ hr₀)
        simp only at het h1 h2; subst het
        refine ⟨_, he, rfl, ?_⟩
        cases act with
        | any =>
          have := allowed _ he rfl r₀ hr₀ a₀ ha₀ h1 rfl
          simp_all
        | is a' =>
          simp only [Pat.hits, beq_iff_eq] at h2; subst h2
          cases res with
          | any => simp [charge, hm]
          | is r' =>
            simp only [Pat.hits, beq_iff_eq] at h1; subst h1
            simp [charge, hm, hfr₀, hfc]
      · -- a cell left over: only the grant of that very cell allows it
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hga hfr
        obtain ⟨hg, hfc⟩ := hga
        obtain ⟨⟨⟨t', res, act⟩, v⟩, he, het, h1, h2⟩ := grant r hr a ha hg
        simp only at het h1 h2; subst het
        refine ⟨_, he, rfl, ?_⟩
        cases res with
        | any =>
          cases act with
          | any =>
            have := allowed _ he rfl r₀ hr₀ a₀ ha₀ rfl rfl
            simp_all
          | is a' =>
            simp only [Pat.hits, beq_iff_eq] at h2; subst h2
            have : fullCol g rs a' = true :=
              List.all_eq_true.mpr fun r' hr' => allowed _ he rfl r' hr' a' ha rfl (by simp [Pat.hits])
            simp_all
        | is r' =>
          simp only [Pat.hits, beq_iff_eq] at h1; subst h1
          cases act with
          | any =>
            have : fullRow g as r' = true :=
              List.all_eq_true.mpr fun a' ha' => allowed _ he rfl r' hr a' ha' (by simp [Pat.hits]) rfl
            simp_all
          | is a' =>
            simp only [Pat.hits, beq_iff_eq] at h2; subst h2
            simp [charge, hm, hfr, hfc]`);
    md(r`Last, the hypothesis the argument needed of compression itself: it writes no key twice, given a universe without repeats. Rows, columns and cells each come from a list without repeats, and keys of different kinds differ in where their ‹*› is.`);
    lean(r`/-- compressFor writes no key twice. -/
theorem compressFor_nodup {T R A : Type} (g : R → A → Bool) (t : T) (rs : List R) (as : List A)
    (hrs : rs.Nodup) (has : as.Nodup) : (compressFor g t rs as).Nodup := by
  simp only [compressFor]
  split
  · exact List.nodup_nil
  · split
    · simp
    · have h1 : ((rs.filter (fullRow g as)).map fun r => (⟨t, .is r, .any⟩ : Key T R A)).Nodup :=
        List.pairwise_map.mpr ((hrs.filter _).imp fun hne heq => hne (by simpa using heq))
      have h2 : ((as.filter (fullCol g rs)).map fun a => (⟨t, .any, .is a⟩ : Key T R A)).Nodup :=
        List.pairwise_map.mpr ((has.filter _).imp fun hne heq => hne (by simpa using heq))
      have h3 : ((rs.filter fun r => !fullRow g as r).flatMap fun r =>
          (as.filter fun a => g r a && !fullCol g rs a).map fun a => (⟨t, .is r, .is a⟩ : Key T R A)).Nodup := by
        refine List.pairwise_flatMap.mpr ⟨fun r _ => ?_, (hrs.filter _).imp fun hne x hx y hy heq => ?_⟩
        · exact List.pairwise_map.mpr ((has.filter _).imp fun hne heq => hne (by simpa using heq))
        · simp only [List.mem_map] at hx hy
          obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, rfl⟩ := hy
          simp at heq; exact hne heq.1
      rw [List.nodup_append, List.nodup_append]
      refine ⟨⟨h1, h2, ?_⟩, h3, ?_⟩
      · intro x hx y hy
        simp only [List.mem_map] at hx hy
        obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, rfl⟩ := hy; simp
      · intro x hx y hy
        simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hx hy
        obtain ⟨_, _, _, _, rfl⟩ := hy
        rcases hx with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp`);
    sec("Exercises");
    md(r`The pieces are proved; the exercises put them together, first for one tenant, then for the whole set.`);
    lx(r`theorem compressFor_minimal (g : R → A → Bool) (t : T) (rs : List R) (as : List A) (hrs : rs.Nodup) (has : as.Nodup) (q : Perms T R A) (hq : grantsOnly q) (agree : ∀ r ∈ rs, ∀ a ∈ as, allows q t r a = g r a) : (compressFor g t rs as).length ≤ q.length := by`, r`Prove that one tenant's compressed keys are no more than the keys of any set of grants that means the same for that tenant.`, r`  have hsub : ∀ c ∈ compressFor g t rs as, c ∈ q.map fun e => charge g rs as e.1 := by
    intro c hc
    obtain ⟨e, he, -, hch⟩ := compressFor_paid g t rs as q hq agree c hc
    exact List.mem_map.mpr ⟨e, he, hch⟩
  have := length_le_of_subset (compressFor_nodup g t rs as hrs has) hsub
  simpa using this`, [
      r`Use ‹length_le_of_subset› with ‹m› the charges of ‹q›'s keys: ‹q.map fun e => charge g rs as e.1›, which is as long as ‹q›.`,
      r`Its first hypothesis is ‹compressFor_nodup›. For the second, each ‹c› has a paying key by ‹compressFor_paid›: ‹obtain ⟨e, he, -, hch⟩ := compressFor_paid g t rs as q hq agree c hc›, and ‹List.mem_map.mpr ⟨e, he, hch⟩›.`,
      r`‹length_le_of_subset› then gives ‹… ≤ (q.map _).length›; ‹simpa using this› rewrites the length of a ‹map›.`,
    ], { start: "  have hsub : ∀ c ∈ compressFor g t rs as, c ∈ q.map fun e => charge g rs as e.1 := by\n    sorry\n  sorry" });
    lx(r`theorem compress_minimal (p q : Perms T R A) (ts : List T) (rs : List R) (as : List A) (hts : ts.Nodup) (hrs : rs.Nodup) (has : as.Nodup) (hq : grantsOnly q) (agree : ∀ t ∈ ts, ∀ r ∈ rs, ∀ a ∈ as, allows q t r a = allows p t r a) : (compress p ts rs as).length ≤ q.length := by`, r`Prove the promise: the set compression sends is as small as any set of grants that allows the same requests on the universe. A key of ‹q› now pays with the charge of its own tenant: ‹charge (allows p e.1.tenant) rs as e.1›.`, r`  have hnodup : (ts.flatMap fun t => compressFor (allows p t) t rs as).Nodup := by
    simp only [List.Nodup, List.pairwise_flatMap]
    refine ⟨fun t _ => compressFor_nodup _ t rs as hrs has, hts.imp ?_⟩
    intro t₁ t₂ hne x hx y hy hxy
    subst hxy
    exact hne ((compressFor_tenant hx).symm.trans (compressFor_tenant hy))
  have hsub : ∀ c ∈ ts.flatMap (fun t => compressFor (allows p t) t rs as),
      c ∈ q.map fun e => charge (allows p e.1.tenant) rs as e.1 := by
    intro c hc
    obtain ⟨t, ht, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨e, he, het, hch⟩ := compressFor_paid (allows p t) t rs as q hq (agree t ht) c hc
    exact List.mem_map.mpr ⟨e, he, by rw [het]; exact hch⟩
  have := length_le_of_subset hnodup hsub
  simpa [compress] using this`, [
      r`The same shape as ‹compressFor_minimal›, for the list of all tenants' keys, ‹ts.flatMap fun t => compressFor (allows p t) t rs as› (‹compress› pairs each with ‹true›, which does not change the length).`,
      r`No repeats: within a tenant by ‹compressFor_nodup›; across two tenants, a key's tenant is the one it was written for (‹compressFor_tenant›). ‹List.pairwise_flatMap› splits ‹Nodup› of a ‹flatMap› into those two parts.`,
      r`Paying: a ‹c› in the list comes from some ‹t ∈ ts› (‹List.mem_flatMap.mp›); ‹compressFor_paid› gives ‹e› with ‹e.1.tenant = t›, and rewriting with that makes its charge the right one.`,
    ], { start: "  have hnodup : (ts.flatMap fun t => compressFor (allows p t) t rs as).Nodup := by\n    sorry\n  have hsub : ∀ c ∈ ts.flatMap (fun t => compressFor (allows p t) t rs as),\n      c ∈ q.map fun e => charge (allows p e.1.tenant) rs as e.1 := by\n    sorry\n  have := length_le_of_subset hnodup hsub\n  simpa [compress] using this" });
    md(r`
> [!summary]
> "Minimal" became a theorem with every word pinned down: among sets of grants, meaning the same on the universe, for a universe that names nothing twice. The proof counts by paying: a cell that is not allowed rules out the broad keys, so each key compression writes forces a different key into any other set that means the same. Neither the class nor the hypothesis on the universe was in the code's comment.
`);
    md(r`What is sent is right and small. The next lesson follows it into the page.`);
  });

  add("07-template.chalk", "The check in the template", "The frontend's check and the precondition it relies on, an input that fools it, “all” over an empty list, and the theorem that ties the page's answer to the server's set, end to end.", ({ sec, md, lean, lx }) => {
    sec("The check in the template");
    md(r`
> [!goal]
> Model the check the page runs, find the precondition it depends on and what breaks without it, and prove the whole path, from the role to what the page shows.
`);
    md(r`The browser gets the compressed set, and the directive asks it questions:

${tsFence(CHECK_TS)}`);
    md(r`‹can› looks for any of the four keys that could apply, and takes a ‹true› among them as a yes. In the model, that is: some key that applies says yes.`);
    lean(r`/-- The frontend's can: some key that applies to the request says yes. -/
def canWire (p : Perms T R A) (t : T) (r : R) (a : A) : Bool :=
  p.any fun e => e.1.covers t r a && e.2

theorem canWire_grants {p : Perms T R A} (hp : grantsOnly p) (t : T) (r : R) (a : A) :
    canWire p t r a = allows p t r a := by
  rw [allows_grants hp]
  apply Bool.eq_iff_iff.mpr
  simp only [canWire, List.any_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨e, he, hc, -⟩; exact ⟨e, he, hc⟩
  · rintro ⟨e, he, hc⟩; exact ⟨e, he, hc, hp e he⟩`);
    md(r`On a set of grants, ‹can› is right. On anything else:`);
    lean(r`example : canWire blocked .t1 .doc .delete = true ∧ allows blocked .t1 .doc .delete = false := by decide`);
    md(r`
> [!mistake]
> Hand ‹can› a role straight from the server, with its deny, and it shows tenant1 a Delete button the role forbids. ‹can› is correct only on sets of grants, and nothing says so: compression's output and a role have the same type, ‹Permissions›. A precondition that lives only in the head of the person who wrote the function is a bug waiting for the next person.
`);
    md(r`The model can carry the precondition in the type. A ‹Wire› is a set together with a proof that it is a set of grants, and the only way to make one from a role is to compress it:`);
    lean(r`/-- What goes over the wire: a set of grants, with the proof. -/
def Wire (T R A : Type) := { p : Perms T R A // grantsOnly p }

def toWire (p : Perms T R A) (ts : List T) (rs : List R) (as : List A) : Wire T R A :=
  ⟨compress p ts rs as, compress_grants p ts rs as⟩

theorem canWire_toWire (p : Perms T R A) (ts : List T) (rs : List R) (as : List A)
    (t : T) (r : R) (a : A) (ht : t ∈ ts) (hr : r ∈ rs) (ha : a ∈ as) :
    canWire (toWire p ts rs as).val t r a = allows p t r a := by
  rw [canWire_grants (toWire p ts rs as).property, toWire, allows_compress p ts rs as t r a ht hr ha]`);
    md(r`‹{ p : Perms T R A // grantsOnly p }› is a **subtype**: values of ‹Perms› that come with a proof of ‹grantsOnly›; ‹.val› is the set and ‹.property› the proof. TypeScript cannot carry the proof, but it can carry the name: a branded type, ‹type WirePermissions = Permissions & { readonly __wire: true }›, returned only by ‹compress› and the only type ‹can› accepts, makes the mistake above a type error.`);
    sec("Some and every");
    lean(r`inductive Match where
  | any | all
  deriving Repr, DecidableEq

/-- *ifPermissions="r; tenants: ts; actions: as; match: m": some pair, or every pair, of a tenant and
    an action is allowed on r. -/
def ifPermissions (p : Perms T R A) (r : R) (ts : List T) (as : List A) : Match → Bool
  | .any => ts.any fun t => as.any fun a => allows p t r a
  | .all => ts.all fun t => as.all fun a => allows p t r a

#eval ifPermissions editor .doc [.t1] [.create, .read] .all
#eval ifPermissions editor .user [.t1] [.read, .delete] .any
#eval ifPermissions editor .user [.t1] [.read, .delete] .all`);
    md(r`
> [!note] Another reading of "all"
> The code takes ‹all› over every pair of a tenant and an action. "Every listed tenant may do some listed action" is another reasonable reading, and someone writing a template may assume it. The model had to pick one, the code's, and the docs should say it in a sentence.
`);
    md(r`
> [!try]
> What does ‹*ifPermissions="doc; tenants: []; actions: [Delete]; match: all"› show, to a user with no permissions at all?
`);
    lean(r`example : ifPermissions ([] : Perms Tenant Res Act) .doc [] [.delete] .all = true := rfl`);
    md(r`
> [!mistake]
> ‹[].every(f)› is ‹true›: every member of an empty list passes, since none fails. So a template whose tenant list comes out empty (the user's tenants not loaded yet, a filter that matched none) shows a Delete button to everyone. It is the empty case of "for all", and [Logic and proof technique](#course=logic&lesson=4) has it as a law: a ‹∀› over nothing is true. Here it is a hole.
`);
    md(r`The fix asks ‹all› for at least one tenant and one action:`);
    lean(r`/-- The check with all asking for at least one tenant and one action. -/
def ifPermissions' (p : Perms T R A) (r : R) (ts : List T) (as : List A) : Match → Bool
  | .any => ifPermissions p r ts as .any
  | .all => !ts.isEmpty && !as.isEmpty && ifPermissions p r ts as .all

example : ifPermissions' ([] : Perms Tenant Res Act) .doc [] [.delete] .all = false := rfl`);
    sec("End to end");
    md(r`The theorem that ties it together: what the page decides from the compressed set is what the role says, for any tenants and actions of the universe, either way of matching.`);
    lean(r`theorem ifPermissions_compress (p : Perms T R A) (uts : List T) (urs : List R) (uas : List A)
    (r : R) (ts : List T) (as : List A) (m : Match)
    (hr : r ∈ urs) (hts : ∀ t ∈ ts, t ∈ uts) (has : ∀ a ∈ as, a ∈ uas) :
    ifPermissions (compress p uts urs uas) r ts as m = ifPermissions p r ts as m := by
  have same : ∀ t ∈ ts, ∀ a ∈ as, allows (compress p uts urs uas) t r a = allows p t r a :=
    fun t ht a ha => allows_compress p uts urs uas t r a (hts t ht) hr (has a ha)
  apply Bool.eq_iff_iff.mpr
  cases m with
  | any =>
    simp only [ifPermissions, List.any_eq_true]
    constructor
    · rintro ⟨t, ht, a, ha, h⟩; exact ⟨t, ht, a, ha, by rw [← same t ht a ha]; exact h⟩
    · rintro ⟨t, ht, a, ha, h⟩; exact ⟨t, ht, a, ha, by rw [same t ht a ha]; exact h⟩
  | all =>
    simp only [ifPermissions, List.all_eq_true]
    constructor
    · intro h t ht a ha; rw [← same t ht a ha]; exact h t ht a ha
    · intro h t ht a ha; rw [same t ht a ha]; exact h t ht a ha`);
    md(r`With ‹allows_expand› for the server's step, it is the whole path: role, expanded, compressed, sent, checked, each step proved to keep what the role allows, for every role, inside the universe.`);
    sec("Exercises");
    lx(r`theorem any_of_all' (p : Perms T R A) (r : R) (ts : List T) (as : List A) (h : ifPermissions' p r ts as .all = true) : ifPermissions' p r ts as .any = true := by`, r`With the fix, ‹all› implies ‹any›, as anyone reading a template expects. Prove it. (Without the fix it is false: the empty list.)`, r`  simp only [ifPermissions', ifPermissions, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, List.any_eq_true] at *
  obtain ⟨⟨hts, has⟩, h⟩ := h
  obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil ts hts
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil as has
  exact ⟨t, ht, a, ha, h t ht a ha⟩`, [
      r`Unfold both sides into statements about members: ‹simp only [ifPermissions', ifPermissions, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, List.any_eq_true] at *›.`,
      r`The hypothesis now says ‹ts ≠ []›, ‹as ≠ []›, and every pair is allowed. ‹List.exists_mem_of_ne_nil› gives a member of a non-empty list.`,
      r`With ‹t ∈ ts› and ‹a ∈ as› in hand, the goal is ‹∃ t, t ∈ ts ∧ ∃ a, a ∈ as ∧ …›: ‹exact ⟨t, ht, a, ha, h t ht a ha⟩›.`,
    ]);
    lx(r`theorem not_any_of_all : ¬ ∀ p : Perms Tenant Res Act, ifPermissions p .doc [] [.delete] .all = true → ifPermissions p .doc [] [.delete] .any = true := by`, r`And without the fix, ‹all› does not imply ‹any›. Prove it, with the empty set as the counterexample.`, r`  intro h
  have := h [] rfl
  revert this
  decide`, [
      r`As in lesson 3: ‹intro h›, use ‹h› on a set, and the result is a false statement Lean can compute.`,
      r`‹have := h [] rfl›, then ‹revert this› and ‹decide›.`,
    ]);
    md(r`
> [!summary]
> The page's check is right only on sets of grants, a precondition the code's types did not carry; the model carries it in a subtype, and TypeScript can carry its name in a branded type. ‹all› over an empty list is true, so an empty tenant list showed everything; asking for at least one fixes it, and then ‹all› implies ‹any›. End to end, what the page shows is what the role allows, for every role, inside the universe.
`);
    md(r`One thing is left: the expand loop itself. The capstone models it step for step and holds it to the specification.`);
  });

  add("08-capstone.chalk", "Capstone: the code against the model", "The expand loop modeled step for step, the assumptions about JavaScript it rests on, two equal roles that it reads differently, the one-line fix, and the proof that the fixed loop computes the specification for every role.", ({ sec, md, lean, lx }) => {
    sec("Capstone: the code against the model");
    md(r`
> [!goal]
> Model a loop exactly as the code runs it, compare it with the specification, find the input where they part, fix the code, and prove the fixed code meets the specification for every input.
`);
    md(r`Lesson 4 specified what expanding should compute. Here is the loop again:

${tsFence(EXPAND_TS)}`);
    md(r`To compare it with the specification, model what it does, step for step: the sort, the two loops, and the object it writes into. A model of code rests on assumptions about the language, and each one belongs in writing:

- ‹Array.prototype.sort› is **stable**: entries that compare equal keep their order. JavaScript has promised that since ES2019.
- An object's keys come back from ‹Object.entries› in the order they were first written, for keys like these that do not look like whole numbers.
- ‹out[key] = v› for a key already there replaces its value; ‹out[key]› for a key never written is ‹undefined›.`);
    lean(r`/-- The cells an entry writes: a * becomes every name the frontend knows. -/
def cells (rs : List R) (as : List A) (k : Key T R A) : List (Key T R A) :=
  let rs' := match k.res with | .any => rs | .is r => [r]
  let as' := match k.act with | .any => as | .is a => [a]
  rs'.flatMap fun r => as'.map fun a => ⟨k.tenant, .is r, .is a⟩

/-- out[key] = allowed for each of an entry's cells: the newest write goes in front. -/
def writeEntry (rs : List R) (as : List A) (out : Perms T R A) (e : Key T R A × Bool) : Perms T R A :=
  (cells rs as e.1).foldl (fun o k => (k, e.2) :: o) out

/-- out[key]: the newest write, or nothing (undefined). -/
def lookup (out : Perms T R A) (k : Key T R A) : Option Bool :=
  (out.find? (·.1 == k)).map (·.2)

/-- The code's sort: most *s first, entries with as many in the order they came (a stable sort by a
    rank of 0, 1 or 2 is these three filters). -/
def sortTS (p : Perms T R A) : Perms T R A :=
  p.filter (·.1.rank == 0) ++ p.filter (·.1.rank == 1) ++ p.filter (·.1.rank == 2)

/-- The code's expand, step for step. -/
def expandTS (p : Perms T R A) (rs : List R) (as : List A) : Perms T R A :=
  (sortTS p).foldl (writeEntry rs as) []

/-- What the page asks of an expanded set: out[key] === true. -/
def canTS (out : Perms T R A) (t : T) (r : R) (a : A) : Bool :=
  lookup out ⟨t, .is r, .is a⟩ == some true`);
    md(r`‹List.foldl› is the ‹for› loop: it starts from ‹[]›, the empty object, and runs ‹writeEntry› on each entry in turn. The object is a list with the newest write in front, and ‹lookup› finds the first, so a later write hides an earlier one, as replacing a value would. A stable sort by a rank that is 0, 1 or 2 is exactly the three filters in order: that is the first assumption, written as a definition.`);
    sec("Two equal roles, two answers");
    md(r`Lesson 2's question comes back: a row and a column of the same rank that disagree. The sort puts them together, in the order the object had them, and the loop writes the later one last:`);
    lean(r`def rowThenCol : Perms Tenant Res Act := [(⟨.t1, .is .doc, .any⟩, false), (⟨.t1, .any, .is .read⟩, true)]
def colThenRow : Perms Tenant Res Act := [(⟨.t1, .any, .is .read⟩, true), (⟨.t1, .is .doc, .any⟩, false)]

#eval canTS (expandTS rowThenCol resources actions) .t1 .doc .read
#eval canTS (expandTS colThenRow resources actions) .t1 .doc .read
#eval allows rowThenCol .t1 .doc .read

/-- The same entries in another order, another answer. -/
example : canTS (expandTS rowThenCol resources actions) .t1 .doc .read ≠
    canTS (expandTS colThenRow resources actions) .t1 .doc .read := by decide`);
    md(r`
> [!mistake]
> ‹{ "tenant1-doc:*": false, "tenant1-*:Read": true }› and the same two keys the other way round are the same role, and the code lets tenant1 read documents under one and not the other. The order of an object's keys is whatever produced it: the order a role editor saved them in, or the JSON the server sent. No test that builds its roles in one order finds this. The model found it by comparing the code with a specification that had to answer the question.
`);
    md(r`The fix is one comparison more in the sort. With as many ‹*›s, grants first and denies after them, so that a deny is written last and wins the tie, as the specification says:

${tsFence(FIXED_SORT_TS)}`);
    lean(r`/-- The fix: at each rank, the grants before the denies, so a deny is written last. -/
def sortFixed (p : Perms T R A) : Perms T R A :=
  [0, 1, 2].flatMap fun n => p.filter (fun e => e.1.rank == n && e.2) ++ p.filter (fun e => e.1.rank == n && !e.2)

def expandFixed (p : Perms T R A) (rs : List R) (as : List A) : Perms T R A :=
  (sortFixed p).foldl (writeEntry rs as) []

example : canTS (expandFixed rowThenCol resources actions) .t1 .doc .read = false := by decide
example : canTS (expandFixed colThenRow resources actions) .t1 .doc .read = false := by decide`);
    md(r`Two examples are not a proof. The rest of the lesson proves that the fixed loop computes ‹allows›, for every role and every request in the universe.`);
    sec("The loop, in the model's words");
    md(r`First, what the loop leaves in ‹out›: for a cell of the universe, the value of the *last* entry that applies to it, in the order the loop runs, or nothing if none does.`);
    lean(r`/-- What the last entry that applies to the request says, if one does. -/
def lastSays (t : T) (r : R) (a : A) : Perms T R A → Option Bool
  | [] => none
  | e :: p => (lastSays t r a p).or (if e.1.covers t r a then some e.2 else none)

theorem lookup_writes (ks : List (Key T R A)) (v : Bool) (out : Perms T R A) (c : Key T R A) :
    lookup (ks.foldl (fun o k => (k, v) :: o) out) c = if c ∈ ks then some v else lookup out c := by
  induction ks generalizing out with
  | nil => simp
  | cons k ks ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases h1 : c ∈ ks
    · simp [h1]
    · by_cases h2 : c = k
      · subst h2; simp [lookup]
      · have : (k == c) = false := by simp; exact fun h => h2 h.symm
        simp [h1, h2, lookup, this]

theorem mem_cells (rs : List R) (as : List A) (k : Key T R A) (t : T) (r : R) (a : A)
    (hr : r ∈ rs) (ha : a ∈ as) : (⟨t, .is r, .is a⟩ : Key T R A) ∈ cells rs as k ↔ k.covers t r a = true := by
  obtain ⟨t', res, act⟩ := k
  cases res <;> cases act <;> simp only [cells, Key.covers, Pat.hits, List.mem_flatMap, List.mem_map,
    List.mem_singleton, Key.mk.injEq, Pat.is.injEq, Bool.and_eq_true, beq_iff_eq] <;> grind

theorem lookup_expand (L out : Perms T R A) (rs : List R) (as : List A) (t : T) (r : R) (a : A)
    (hr : r ∈ rs) (ha : a ∈ as) :
    lookup (L.foldl (writeEntry rs as) out) ⟨t, .is r, .is a⟩ = (lastSays t r a L).or (lookup out ⟨t, .is r, .is a⟩) := by
  induction L generalizing out with
  | nil => simp [lastSays]
  | cons e L ih =>
    simp only [List.foldl_cons, ih, writeEntry, lookup_writes, mem_cells rs as e.1 t r a hr ha, lastSays]
    cases lastSays t r a L <;> by_cases h : e.1.covers t r a = true <;> simp [h]`);
    md(r`‹x.or y› is ‹x› if it is a value, else ‹y›. ‹lookup_writes› is one entry's inner loops: after writing ‹v› to each key of ‹ks›, a key reads ‹v› if it was one of them. ‹mem_cells› says an entry writes a cell of the universe exactly when it applies to it, the place where the ‹*›s meet the universe. ‹lookup_expand› is the whole loop, by induction on the entries.`);
    sec("The sorted order, in the model's words");
    md(r`The fixed sort is six filters in a row. The last entry that applies, in a list made of pieces, is in the last piece that has one; and in a piece whose entries all say the same, it says that:`);
    lean(r`theorem lastSays_append (p q : Perms T R A) (t : T) (r : R) (a : A) :
    lastSays t r a (p ++ q) = (lastSays t r a q).or (lastSays t r a p) := by
  induction p with
  | nil => simp [lastSays]
  | cons e p ih => simp [lastSays, ih, Option.or_assoc]

theorem lastSays_filter (p : Perms T R A) (f : Key T R A × Bool → Bool) (v : Bool)
    (hv : ∀ e ∈ p, f e = true → e.2 = v) (t : T) (r : R) (a : A) :
    lastSays t r a (p.filter f) = if p.any (fun e => e.1.covers t r a && f e) then some v else none := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    have ih := ih (fun e' h' => hv e' (by simp [h']))
    by_cases hf : f e = true
    · have he := hv e (by simp) hf
      simp only [List.filter_cons, hf, ite_true, lastSays, ih, List.any_cons, he]
      by_cases hc : e.1.covers t r a = true <;> by_cases hp : (p.any fun e => e.1.covers t r a && f e) = true <;> simp [hc, hp]
    · simp only [List.filter_cons, hf, Bool.false_eq_true, ite_false, ih, List.any_cons, Bool.and_false, Bool.false_or]`);
    md(r`And the specification in the same words: at one rank, a deny that applies decides no; otherwise a grant that applies decides yes; otherwise the rank says nothing.`);
    lean(r`theorem verdictAt_split (p : Perms T R A) (n : Nat) (t : T) (r : R) (a : A) :
    verdictAt p n t r a =
      (if p.any (fun e => e.1.covers t r a && (e.1.rank == n && !e.2)) then some false else none).or
        (if p.any (fun e => e.1.covers t r a && (e.1.rank == n && e.2)) then some true else none) := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    rw [verdictAt_cons, ih]
    obtain ⟨k, v⟩ := e
    simp only [List.any_cons]
    by_cases hF : (p.any fun e => e.1.covers t r a && (e.1.rank == n && !e.2)) = true <;>
    by_cases hT : (p.any fun e => e.1.covers t r a && (e.1.rank == n && e.2)) = true <;>
    by_cases hc : k.covers t r a = true <;> by_cases hn : (k.rank == n) = true <;> cases v <;>
      simp [hF, hT, hc, hn]

theorem beq_some_true (o : Option Bool) : (o == some true) = o.getD false := by
  rcases o with _ | _ | _ <;> rfl

theorem allows_eq_or (p : Perms T R A) (t : T) (r : R) (a : A) :
    allows p t r a = (((verdictAt p 2 t r a).or (verdictAt p 1 t r a)).or (verdictAt p 0 t r a)).getD false := by
  unfold allows
  split <;> simp_all`);
    sec("The fixed loop meets the specification");
    md(r`Now the two sides are written in the same words, and the theorem is a matter of rewriting both into them:`);
    lean(r`/-- The fixed code computes what the role allows, for every role and every request in the universe. -/
theorem canTS_fixed (p : Perms T R A) (rs : List R) (as : List A) (t : T) (r : R) (a : A)
    (hr : r ∈ rs) (ha : a ∈ as) : canTS (expandFixed p rs as) t r a = allows p t r a := by
  have hF : ∀ n, ∀ e ∈ p, (e.1.rank == n && !e.2) = true → e.2 = false := by
    intro n e _ h; simp at h; simp [h.2]
  have hT : ∀ n, ∀ e ∈ p, (e.1.rank == n && e.2) = true → e.2 = true := by
    intro n e _ h; simp at h; exact h.2
  simp only [canTS, expandFixed, lookup_expand _ _ rs as t r a hr ha, sortFixed, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, lastSays_append, lastSays_filter _ _ _ (hF _), lastSays_filter _ _ _ (hT _),
    allows_eq_or, verdictAt_split]
  simp only [lookup, List.find?_nil, Option.map_none, Option.or_none]
  exact beq_some_true _`);
    md(r`The loop's last write, through ‹lookup_expand›, is the last of the six pieces that has an entry applying to the request (‹lastSays_append›), saying that piece's value (‹lastSays_filter›): denies of rank 2, else grants of rank 2, else denies of rank 1, and so on down. That is ‹allows›, rank by rank through ‹verdictAt_split›. The original loop fails here at one point only: within a rank its entries are not split into grants and then denies, so ‹lastSays_filter› has no single value to say.`);
    sec("Exercises");
    lx(r`theorem expandTS_wrong : ¬ ∀ p : Perms Tenant Res Act, canTS (expandTS p resources actions) .t1 .doc .read = allows p .t1 .doc .read := by`, r`Prove that the original loop does not meet the specification.`, r`  intro h
  have := h rowThenCol
  revert this
  decide`, [
      r`One counterexample is enough; which of the two roles does the loop get wrong?`,
      r`‹intro h›, ‹have := h rowThenCol›, ‹revert this›, ‹decide›.`,
    ]);
    lx(r`theorem expandFixed_order (p q : Perms T R A) (h : ∀ e, e ∈ p ↔ e ∈ q) (rs : List R) (as : List A) (t : T) (r : R) (a : A) (hr : r ∈ rs) (ha : a ∈ as) : canTS (expandFixed p rs as) t r a = canTS (expandFixed q rs as) t r a := by`, r`Prove that the fixed loop no longer depends on the order of a role's keys: two roles with the same entries expand to sets the page reads the same way.`, r`  rw [canTS_fixed p rs as t r a hr ha, canTS_fixed q rs as t r a hr ha, allows_sameMembers h]`, [
      r`No induction needed: two theorems of this course do it.`,
      r`‹canTS_fixed› turns each side into ‹allows›, and lesson 2's ‹allows_sameMembers› says ‹allows› ignores the order.`,
    ]);
    md(r`
> [!summary]
> The loop was modeled as it runs, with its assumptions about JavaScript written down. Compared with the specification, it parted from it on two equal roles written in different orders; the fix was one comparison in the sort, and the proof covers every role and every request in the universe. The proof is about the model of the code, so it is as good as the model: the assumptions are where to look if the code and the proof ever disagree.
`);
    sec("The modeler's checklist");
    md(r`What this course did, as steps to take on the next system:

1. **Write down the promises** the code makes, in words, before any Lean (lesson 1).
2. **Decide what the model keeps**, and write down what it leaves out and what it assumes; the parsing rule was found there (lesson 1).
3. **Specify the meaning independently of the code** under test, and let the function force every open question to an answer, such as a tie between equal keys (lesson 2).
4. **Prove the model faithful** to what it represents, as order not mattering made a list an object (lesson 2).
5. **State the guarantees as theorems**, and try to break each one; a counterexample is a result too (lesson 3).
6. **Read every hypothesis** as a case the promise does not cover: the universe (lesson 4), the repeats (lesson 6).
7. **Qualify the promises** until they are true: smallest among sets of grants (lessons 5 and 6).
8. **Look for preconditions** a function relies on and its types do not carry, and the empty cases (lesson 7).
9. **Model the code as it runs**, compare it with the specification, and prove the fix (lesson 8).`);
  });
}, { leanPrelude: true });

// ---------------------------------------------------------------------------------------------------
// Course 2. Lessons 1–4 are the chapters of notebooks/order-lattices.chalk (From Zero to Propagators,
// Part I), split at its section headings; each carries the earlier chapters' `let` cells it reads.
const book = JSON.parse(readFileSync(new URL("../../notebooks/order-lattices.chalk", import.meta.url), "utf8")).cells;
const at = (prefix) => book.findIndex((c) => c.type === "section" && c.src.startsWith(prefix));
const chapters = [[at("1 ·"), at("2 ·")], [at("2 ·"), at("3 ·")], [at("3 ·"), at("4 ·")], [at("4 ·"), at("Where Part II goes")]];
/** A notebook cell as a lesson's: its source and how it is shown, without saved outputs. */
const fresh = (c) => ({ src: c.src, ...(c.type ? { type: c.type } : {}), showWork: !!c.showWork, label: null,
  ...(c.stepwise !== undefined ? { stepwise: c.stepwise } : {}), ...(c.slider ? { slider: c.slider, mode: c.mode ?? "raw" } : {}) });
/** Lesson 11's reachability step on the subsets of {a, b, c, d}: S ↦ {a} ∪ S ∪ succ(S), edges a→b, b→c, d→a. */
const reachMap = "{}->{a}, {a}->{a,b}, {b}->{a,b,c}, {c}->{a,c}, {d}->{a,d}, {a,b}->{a,b,c}, {a,c}->{a,b,c}, {a,d}->{a,b,d}, {b,c}->{a,b,c}, {b,d}->{a,b,c,d}, {c,d}->{a,c,d}, {a,b,d}->{a,b,c,d}, {a,c,d}->{a,b,c,d}, {b,c,d}->{a,b,c,d}";
/** The same step from d: S ↦ {d} ∪ S ∪ succ(S). */
const reachFromD = "{}->{d}, {a}->{a,b,d}, {b}->{b,c,d}, {c}->{c,d}, {d}->{a,d}, {a,b}->{a,b,c,d}, {a,c}->{a,b,c,d}, {a,d}->{a,b,d}, {b,c}->{b,c,d}, {b,d}->{a,b,c,d}, {c,d}->{a,c,d}, {a,b,c}->{a,b,c,d}, {a,b,d}->{a,b,c,d}, {a,c,d}->{a,b,c,d}, {b,c,d}->{a,b,c,d}";
const letName = (src) => /^\s*let\s+([A-Za-z_][A-Za-z0-9_]*)\s*=/.exec(src)?.[1];
/** The `let` cells of chapters before `k` that chapter `k`'s math cells read (with what they read), in order. */
function carried(k) {
  const earlier = book.slice(0, chapters[k][0]).filter((c) => !c.type && letName(c.src));
  const defs = new Map(earlier.map((c) => [letName(c.src), c]));
  const need = new Set();
  const want = (src, bound) => {
    for (const id of src.match(/\b[A-Za-z_][A-Za-z0-9_]*\b/g) ?? []) {
      if (defs.has(id) && !bound.has(id) && !need.has(id)) { need.add(id); want(defs.get(id).src.replace(/^\s*let\s+\w+\s*=/, ""), bound); }
    }
  };
  const bound = new Set();
  for (const c of book.slice(...chapters[k])) {
    if (c.type) continue;
    want(c.src.replace(/^\s*let\s+\w+\s*=/, ""), bound);
    const n = letName(c.src); if (n) bound.add(n);
  }
  return earlier.filter((c) => need.has(letName(c.src)));
}
/** Chapter `k` as lesson cells: its heading, the goal, the lesson's own opening (`opening(L)` writes it: the
 *  question the chapter answers), the cells the earlier chapters left, then the chapter. */
function chapter(L, k, goal, opening = () => {}) {
  const cells = book.slice(...chapters[k]).map(fresh);
  L.cells.push(cells[0]);
  L.md(goal);
  opening(L);
  const prior = carried(k);
  if (prior.length) {
    L.md(r`From the earlier lessons, the names this one uses:`);
    for (const c of prior) L.cells.push(fresh(c));
  }
  L.cells.push(...cells.slice(1));
}

course("order-lattices", "Order and lattices",
  "From Zero to Propagators: partial orders, lattices and fixed points; semilattices as merges, access decisions and information flow; Galois connections; and propagator networks in Lean, ending with a Sudoku solver.",
  "Discrete mathematics", (add, app) => {

  /** The permissions on a file: the first picture of an order in which two things need not compare. */
  const perm = "let Perm = poset({none, read, write, rw}; none < read, none < write, read < rw, write < rw)";

  add("01-partial-orders.chalk", "Relations and partial orders", "What \"at most\" has to mean: partial orders on numbers, divisibility and sets, Hasse diagrams, and the definitions in Lean.", (L) => {
    chapter(L, 0, r`
> [!goal]
> Say exactly what "at most" must mean, recognise a partial order (divisibility, subsets, chains), read its Hasse diagram, and state the definition in Lean.
`, ({ md, m }) => {
      md(r`Some things line up: ages, prices, dates. Many things we still call "more" or "later" do not.

- Two people edit copies of a document offline. Each copy is later than the one they started from, but neither is later than the other.
- Permission to read and permission to write are each more than no permission and less than both, yet neither is more than the other.
- $4$ and $6$ both divide $12$, but neither divides the other.

Here are the permissions as an order. The engine draws it with "more" upwards, one edge for each step up:`);
      m(perm);
      m("le(Perm, read, write)", { work: true });
      md(r`
> [!try]
> What is the least a relation "$x$ is at most $y$" must satisfy to deserve the name? Make a list before reading on.

Three properties come up, and the chapter below names them. Everything is at most itself (**reflexive**). "At most" passes along: $x \le y$ and $y \le z$ give $x \le z$ (**transitive**). And if $x \le y$ and $y \le x$, then $x$ and $y$ are the same thing (**antisymmetric**), or else "at most" could not tell them apart. "Any two can be compared" is not on the list. Leaving it off is the point: it is what *partial* means.
`);
      md(r`
> [!note] Reading the cells
> Turn on **show work** (the ▸ beside a cell) to see how the engine decided an answer. The Lean cells are the book's definitions and proofs, checked by Lean 4 in your browser; with the cursor inside a proof, the **Lean goals** tab shows what is left to prove. The first time, Lean is a large download (about 140 MB, kept afterwards), so the Lean cells can take a minute while the engine's cells already answer.
`);
    });
    L.sec("Exercises");
    L.md(r`Answer ‹true› or ‹false›, or with an element or a set.`);
    L.ex("le(D, 4, 12)", r`In the divisors of 12, is $4 \le 12$?`, [r`$a \le b$ here means $a$ divides $b$.`]);
    L.ex("le(D, 4, 6)", r`In the divisors of 12, is $4 \le 6$?`, [r`Does 4 divide 6?`]);
    L.ex("le(P3, {a}, {a, b})", r`Among the subsets of $\{a, b, c\}$, is $\{a\} \le \{a, b\}$?`, [r`The order is inclusion.`]);
    L.md(r`Why antisymmetry? Ann and Bob are the same age and Cy is older. Here is "is no older than" as a relation, each arrow $x \to y$ read "$x$ is no older than $y$":`);
    L.m("let Age = rel({ann, bob, cy}; ann->ann, bob->bob, cy->cy, ann->bob, bob->ann, ann->cy, bob->cy)");
    L.ex("antisymmetric(Age)", r`Is ‹Age› antisymmetric?`, [
      r`Ann is no older than Bob, and Bob is no older than Ann. Are they the same person?`,
      r`‹Age› is reflexive and transitive but not antisymmetric: a *preorder*. It orders ages, not people; treat people of the same age as one element and it becomes a partial order.`,
    ]);
    L.md(r`
> [!summary]
> A partial order is reflexive, antisymmetric and transitive; not every two elements need be comparable. Divisibility, inclusion and $\le$ on numbers are the first examples, and a Hasse diagram draws one by its covers.

Without comparability two elements may have no larger one: neither read nor write is above the other. What takes the place of "the larger of the two" is the next lesson's question.
`);
  });

  add("02-special-elements.chalk", "Special elements and monotone maps", "What replaces \"the larger of two\": bounds, joins and meets, when they fail to exist, and maps that respect the order.", (L) => {
    chapter(L, 1, r`
> [!goal]
> Find what replaces "the larger of two" in a partial order, the join, see when it does not exist, and tell a monotone map from one that is not.
`, ({ md, m }) => {
      md(r`Any two numbers have a larger one, $\max(x, y)$. Read and write have none: neither is above the other. What is the best substitute?

> [!try]
> Before running the cell: what should "read combined with write" be, and what makes it *the* answer rather than just *an* answer?`);
      m(perm);
      m("join(Perm, read, write)", { work: true });
      md(r`It must be above both: an **upper bound**. Of the upper bounds it should be the least, so that it adds nothing neither side asked for: the **least upper bound**, or **join**, $\mathrm{read} \vee \mathrm{write} = \mathrm{rw}$. Merging what two people know works the same way: the least state of knowledge that contains both. The chapter makes this precise, and finds posets where no least upper bound exists, one of them in a published figure that claims otherwise.

It ends with the maps that respect an order, **monotone** maps: give one more, and it gives back more. They are the maps whose fixed points the later lessons compute.`);
    });
    L.sec("Exercises");
    L.ex("upper(E, {c, d})", r`List the upper bounds of $c$ and $d$ in $E$.`, [r`Everything above both $c$ and $d$.`]);
    L.ex("minimal(T)", r`List the minimal elements of $T$.`, [r`Nothing is strictly below a minimal element.`]);
    L.ex("join(D, 4, 6)", r`In the divisors of 12, what is $4 \vee 6$?`, [r`The least common multiple.`]);
    L.ex("monotone(D, k)", r`Is the map ‹k› monotone? Answer ‹true› or ‹false›.`, [r`‹k› sends 2 to 3 and fixes everything else. Look at $2 \le 4$.`]);
    L.md(r`
> [!summary]
> A maximum is above everything; a maximal element has nothing above it. The join of two elements is their least upper bound, when there is one. A monotone map keeps the order.

Every two divisors of 12 have a join and a meet; the vee's two upper elements have no join, and $c$ and $d$ in $E$ have none either. Posets in which every pair has both are lattices: next.
`);
  });

  add("03-lattices.chalk", "Lattices", "Posets where every pair has a join and a meet: duality, the standard examples, and distributivity.", (L) => {
    chapter(L, 2, r`
> [!goal]
> Decide whether a poset is a lattice, compute in the standard ones (Booleans, powersets, divisors), and see duality and the two lattices that are not distributive.
`, ({ md, m }) => {
      md(r`The join answers "the least thing that contains both", when there is one. A merge that sometimes has no answer is no use to a program, so ask for posets where every pair has a join, and also a **meet**: the greatest thing below both, what two states have in common.

> [!try]
> Predict, then check below: which of these is a lattice? The permissions diamond; the vee, $a < b$ and $a < c$; the divisors of 12.`);
      m(perm);
      m("lattice(Perm)", { work: true });
    });
    L.sec("Exercises");
    L.ex("lattice(V)", r`Is the "vee" $V$ a lattice?`, [r`Do $b$ and $c$ have a join?`]);
    L.ex("meet(D, 4, 6)", r`In the divisors of 12, what is $4 \wedge 6$?`, [r`The greatest common divisor.`]);
    L.ex("join(Dop, 4, 6)", r`In the dual of the divisors of 12, what is $4 \vee 6$?`, [r`In the dual, joins are the original meets.`]);
    L.md(r`
> [!summary]
> A lattice has every pairwise join and meet. Turning the order upside down swaps them (duality). Booleans, powersets and divisors are lattices; the vee is not, and M₃ and N₅ are lattices that fail the distributive law.

In a lattice any two elements can be merged. Next, a map applied again and again until nothing changes: when that stops, and where.
`);
  });

  add("04-fixed-points.chalk", "Complete lattices and fixed points", "Apply until nothing changes: complete lattices, the Knaster–Tarski theorem, and least fixed points by iteration.", (L) => {
    chapter(L, 3, r`
> [!goal]
> See why "apply until nothing changes" stops and what it finds: the least fixed point of a monotone map, by Knaster–Tarski in general and by iterating from the bottom on a finite lattice.
`, ({ md }) => {
      md(r`Many computations are a loop: apply a rule, then again, until nothing changes. Closing a set of facts under some rules, finding everything reachable from a start, solving constraints. Two questions decide whether such a loop is any good: does it stop, and does its answer depend on accidents such as where it started?

> [!try]
> Take the map on the divisors of 12 that sends $1 \mapsto 2$ and $3 \mapsto 6$ and fixes the rest (‹f› below). Start at $1$ and apply it until nothing changes; then start at $12$. Do you land in the same place? Which elements does it not move at all?`);
    });
    L.sec("Exercises");
    L.ex("lfp(D, f)", r`What is the least fixed point of ‹f›?`, [r`Start at $\bot = 1$ and apply ‹f› until nothing changes.`]);
    L.ex("gfp(D, f)", r`And the greatest?`, [r`Start at $\top = 12$.`]);
    L.ex("fixpoints(D, one)", r`List the fixed points of ‹one›, the map sending everything to 1.`, []);
    L.md(r`A new map: ‹tri› multiplies by 3 where the product is still a divisor of 12, and fixes the rest.`);
    L.m("let tri = map(D; 1 -> 3, 2 -> 6, 4 -> 12)");
    L.ex("lfp(D, tri)", r`Iterate by hand from $\bot$: what is the least fixed point of ‹tri›?`, [r`$1 \mapsto 3$, and then?`, r`‹tri› is monotone (check it with ‹monotone(D, tri)›), so where the chain stops is the least fixed point.`]);
    L.md(r`
> [!summary]
> On a complete lattice every monotone map has a least and a greatest fixed point (Knaster–Tarski). With a bottom and no infinite ascending chains, on any finite lattice for instance, the least one is reached by iterating from $\bot$. Monotonicity makes the chain climb: $\bot \le f(\bot)$, and $f^n(\bot) \le f^{n+1}(\bot)$ gives $f^{n+1}(\bot) \le f^{n+2}(\bot)$. Finite height means it can climb only finitely often. Where it stops is a fixed point, and below every other one.

So far a join was found by searching a picture. Next, turned around: the join as an operation, a way of merging two states, and the laws any such merge must obey.
`);
  });

  add("05-semilattices.chalk", "Semilattices: the laws of a merge", "Messages arrive in any order, grouped any way, twice: the three laws a merge needs, and the order every such merge hides.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Semilattices: the laws of a merge");
    md(r`
> [!goal]
> Derive the three laws a merge must obey from the ways messages travel, and recover an order from any operation that obeys them.
`);
    md(r`Two copies (**replicas**) of some data, say the highest score seen in a game, live on two machines. Now and then each sends its state to the other, which **merges** it into its own: $x \cdot y$. The network is unreliable in three ways:

1. messages arrive in any order;
2. a replica may merge a batch of messages before passing on the result;
3. a message may arrive twice.

We want two replicas that have received the same messages to hold the same value, however the network behaved.

> [!try]
> Before reading on, turn each of the three hazards into an equation the merge must satisfy.
`);
    sec("Three hazards, three laws");
    md(r`Any order: $x \cdot y = y \cdot x$, **commutative**. Any grouping: $(x \cdot y) \cdot z = x \cdot (y \cdot z)$, **associative**. Twice: $x \cdot x = x$, **idempotent**: merging what you already have changes nothing.

Each law is needed. Here are natural merges, written as tables (row $x$, column $y$ holds $x \cdot y$), each breaking one law. "Keep the newer one", $x \cdot y = y$, depends on which message arrived last:`);
    m("let K = op({a, b, c}; [a, b, c; a, b, c; a, b, c])");
    m("commutative(K)", { work: true });
    md(r`"Average, rounded down" depends on how the messages were batched:`);
    m("let AVG = op({0, 1, 2}; [0, 0, 1; 0, 1, 1; 1, 1, 2])");
    m("associative(AVG)", { work: true });
    md(r`"Add" (capped at 2, to stay in the set) counts a duplicated message twice:`);
    m("let ADD = op({0, 1, 2}; [0, 1, 2; 1, 2, 2; 2, 2, 2])");
    m("fold(ADD; 1)");
    m("fold(ADD; 1, 1)", { work: true });
    md(r`"Keep the larger", $\max$, survives all three:`);
    m("let M = op({0, 1, 2}; [0, 1, 2; 1, 1, 2; 2, 2, 2])");
    m("semilattice(M)", { work: true });
    md(r`
> [!definition] Semilattice
> A **semilattice** is a set with an operation that is **associative**, **commutative** and **idempotent**: an operation whose result does not depend on the order, the grouping or the repetition of what it combines.
`);
    md(r`Union on the subsets of $\{a, b\}$ is another; set elements are written as sets:`);
    m("let U = op({{}, {a}, {b}, {a,b}}; [{}, {a}, {b}, {a,b}; {a}, {a}, {a,b}, {a,b}; {b}, {a,b}, {b}, {a,b}; {a,b}, {a,b}, {a,b}, {a,b}])");
    m("semilattice(U)");
    m("identity(M)");
    md(r`An **identity**, an element that changes nothing, is the natural starting state of a replica that has heard nothing yet: $0$ for $\max$, $\varnothing$ for union.`);
    sec("The order hiding in a merge");
    md(r`$\max$ merges $0, 1, 2$, which are ordered $0 < 1 < 2$; union merges sets, which are ordered by $\subseteq$. In both, the merge is the join of the order.

> [!try]
> Given only the table of a semilattice, how would you get the order back? Ask when merging $x$ into $y$ tells $y$ nothing new.
`);
    md(r`
> [!theorem] A semilattice is a partial order
> Define $x \le y$ when $x \cdot y = y$. Idempotence makes it reflexive, commutativity antisymmetric, associativity transitive, and then $x \cdot y$ is the least upper bound of $x$ and $y$.
`);
    m("order(M)", { work: true });
    m("order(U)");
    md(r`The union table gives back the powerset's diamond. The engine's ‹order› is proved to produce a partial order whose join is the operation (‹semilattice_order›). Without the laws there is no order to find: averaging is refused, with the triple that breaks associativity.`);
    m("order(AVG)");
    md(r`So the laws a merge needs and the laws of a join are the same three. A safe merge *is* the join of an order, "knows at least as much as", and every merge moves a replica up it.`);
    sec("In Lean");
    md(r`The same definitions as a class, and the order it induces, proved a partial order:`);
    lean(r`class Semilattice (α : Type) where
  merge : α → α → α
  merge_comm  : ∀ (a b : α), merge a b = merge b a
  merge_assoc : ∀ (a b c : α), merge (merge a b) c = merge a (merge b c)
  merge_idem  : ∀ (a : α), merge a a = a

export Semilattice (merge merge_comm merge_assoc merge_idem)

/-- The order a semilattice induces: a is below b when merging a into b changes nothing. -/
def Semilattice.le {α : Type} [Semilattice α] (a b : α) : Prop := merge a b = b

theorem Semilattice.le_refl' {α : Type} [Semilattice α] (a : α) : Semilattice.le a a := merge_idem a

theorem Semilattice.le_antisymm' {α : Type} [Semilattice α] (a b : α)
    (h1 : Semilattice.le a b) (h2 : Semilattice.le b a) : a = b := by
  unfold Semilattice.le at h1 h2
  rw [← h2, merge_comm, h1]

theorem Semilattice.le_trans' {α : Type} [Semilattice α] (a b c : α)
    (h1 : Semilattice.le a b) (h2 : Semilattice.le b c) : Semilattice.le a c := by
  unfold Semilattice.le at *
  rw [← h2, ← merge_assoc, h1]

/-- So every semilattice is a partial order. -/
@[reducible] def Semilattice.toPartialOrder (α : Type) [Semilattice α] : PartialOrder α where
  le := Semilattice.le
  le_refl := Semilattice.le_refl'
  le_antisymm := Semilattice.le_antisymm'
  le_trans := Semilattice.le_trans'`);
    md(r`The merge of two elements is above both, and below anything above both: it is their join.`);
    lx(r`theorem Semilattice.le_merge_left {α : Type} [Semilattice α] (a b : α) : Semilattice.le a (merge a b) := by`, r`Prove that $a \le a \cdot b$.`, r`  unfold Semilattice.le
  rw [← merge_assoc, merge_idem]`, [r`‹unfold Semilattice.le› turns the goal into ‹merge a (merge a b) = merge a b›.`, r`Regroup with ‹merge_assoc› (right to left), then ‹merge_idem›.`]);
    lean(r`theorem Semilattice.le_merge_right {α : Type} [Semilattice α] (a b : α) : Semilattice.le b (merge a b) := by
  unfold Semilattice.le
  rw [merge_comm a b, ← merge_assoc, merge_idem]

theorem Semilattice.merge_le {α : Type} [Semilattice α] (a b c : α)
    (h1 : Semilattice.le a c) (h2 : Semilattice.le b c) : Semilattice.le (merge a b) c := by
  unfold Semilattice.le at *
  rw [merge_assoc, h2, h1]`);
    sec("Exercises");
    md(r`Answer ‹true› or ‹false›, or with an element.`);
    m("let W = op({0, 1, 2, 3}; [0, 1, 2, 3; 1, 1, 3, 3; 2, 3, 2, 3; 3, 3, 3, 3])");
    ex("semilattice(W)", r`Is $W$ a semilattice?`, [r`Check the diagonal first, then whether the table is symmetric.`]);
    ex("identity(W)", r`What is the identity of $W$?`, [r`The row that copies the header.`]);
    ex("join(order(W), 1, 2)", r`In the order $W$ gives, what is the join of $1$ and $2$? Read it off the table before computing it.`, [r`The join of the order is the merge: row 1, column 2.`]);
    ex("associative(K)", r`Is "keep the newer one" associative?`, [r`$(x \cdot y) \cdot z = z$ and $x \cdot (y \cdot z) = z$.`]);
    md(r`
> [!summary]
> A merge that ignores order, grouping and repetition is associative, commutative and idempotent: a semilattice. Every semilattice is an order, $x \le y$ exactly when $x \cdot y = y$, and its merge is the join. A table decides the three laws, and a failure is a triple or a pair you can point at.

$\max$ and union are merges of this kind. Next: the merges real systems use, for records of several fields and for "the last write wins", and whether they are joins too.
`);
  });

  add("06-merges.chalk", "A merge is a join", "Records merged field by field and last-writer-wins registers: merges that are joins, built and proved in Lean.", ({ sec, md, m, ex, lean, lx }) => {
    sec("A merge is a join");
    md(r`
> [!goal]
> Build merges that are joins for records and for timestamped values ("last writer wins"), and prove their laws once and for all in Lean.
`);
    md(r`Lesson 5 found the laws a merge needs, in $\max$ and in union. Real replicated state is richer. A user profile has a visit count and a "verified" flag: can it be merged field by field? A setting should hold the last value anyone wrote, but "keep the newer one" was not commutative. This lesson builds both merges and checks their laws.

First, what the laws buy. With $\max$, neither the order of the states nor their repetition makes a difference.

> [!try]
> Predict both folds before running them: the same states, shuffled, one of them sent twice.
`);
    m("let M = op({0, 1, 2}; [0, 1, 2; 1, 1, 2; 2, 2, 2])");
    m("fold(M; 2, 0, 1)", { work: true });
    m("fold(M; 1, 0, 2, 2, 0)", { work: true });
    md(r`Replicas that merge with a join therefore **converge**: two that have received the same states, in any order, grouped any way, any number of times, hold the same value.`);
    sec("Records merge field by field");
    md(r`A record of two fields can merge each field with that field's merge. Each law for pairs is the same law in each field, so it is a join again:`);
    md(r`
> [!theorem] Products of semilattices
> If $A$ and $B$ are semilattices, so is $A \times B$ with $(a, b) \cdot (a', b') = (a \cdot a', b \cdot b')$. Its order is the product order.
`);
    m("let C2 = chain(2)");
    m("let R2 = product(C2, C2)");
    m("join(R2, (0, 1), (1, 0))", { work: true });
    m("let JR = joinop(R2)");
    m("semilattice(JR)");
    md(r`Each replica had learnt one field; the merge keeps both, and nothing more: the least record that knows everything either knew.`);
    sec("In Lean");
    lean(r`instance : Semilattice Nat where
  merge := max
  merge_comm := Nat.max_comm
  merge_assoc := Nat.max_assoc
  merge_idem := Nat.max_self

instance : Semilattice Bool where
  merge := (· || ·)
  merge_comm := by decide
  merge_assoc := by decide
  merge_idem := by decide

/-- A record merges field by field: proved once, for any two field types. -/
instance {α β : Type} [Semilattice α] [Semilattice β] : Semilattice (α × β) where
  merge p q := (merge p.1 q.1, merge p.2 q.2)
  merge_comm p q := by rw [merge_comm p.1, merge_comm p.2]
  merge_assoc p q r := by simp only [merge_assoc]
  merge_idem p := by simp only [merge_idem]

#eval merge (3, true) (5, false)`);
    sec("Last writer wins");
    md(r`A register holds one value, and the last write should win. "Keep the newer one" failed because "newer" meant "arrived later", and messages arrive at two replicas in different orders. Put the time into the data instead: every write carries a timestamp, and the merge keeps the one with the later timestamp. Now both replicas compare the same numbers. One gap is left: two writes with the same timestamp.

> [!try]
> What should the merge do on a tie, so that it stays commutative?
`);
    md(r`
> [!definition] Last-writer-wins register
> A value with a timestamp; the merge keeps the later one, and on a tie the larger value, so that the merge is commutative even when two replicas write at the same time.
`);
    lean(r`/-- A last-writer-wins register: a timestamp and a value. -/
structure LWW where
  ts  : Nat
  val : Nat
  deriving Repr, DecidableEq

/-- a wins over b: a later timestamp, or the same one and a value at least as large. -/
def LWW.beats (a b : LWW) : Prop := b.ts < a.ts ∨ (b.ts = a.ts ∧ b.val ≤ a.val)
instance (a b : LWW) : Decidable (a.beats b) := inferInstanceAs (Decidable (_ ∨ _))

def LWW.merge (a b : LWW) : LWW := if a.beats b then a else b

theorem LWW.merge_comm (a b : LWW) : a.merge b = b.merge a := by
  rcases a with ⟨t1, v1⟩; rcases b with ⟨t2, v2⟩
  simp only [LWW.merge]
  by_cases h1 : (LWW.mk t1 v1).beats ⟨t2, v2⟩ <;> by_cases h2 : (LWW.mk t2 v2).beats ⟨t1, v1⟩ <;>
    simp only [h1, h2, ↓reduceIte, LWW.mk.injEq] <;> simp only [LWW.beats] at * <;> omega

theorem LWW.merge_assoc (a b c : LWW) : (a.merge b).merge c = a.merge (b.merge c) := by
  rcases a with ⟨t1, v1⟩; rcases b with ⟨t2, v2⟩; rcases c with ⟨t3, v3⟩
  simp only [LWW.merge]
  by_cases h12 : (LWW.mk t1 v1).beats ⟨t2, v2⟩ <;> by_cases h23 : (LWW.mk t2 v2).beats ⟨t3, v3⟩ <;>
    by_cases h13 : (LWW.mk t1 v1).beats ⟨t3, v3⟩ <;> simp only [h12, h23, h13, ↓reduceIte] <;>
    simp only [LWW.beats] at * <;> first | rfl | omega

theorem LWW.merge_idem (a : LWW) : a.merge a = a := by
  simp [LWW.merge, LWW.beats]

instance : Semilattice LWW where
  merge := LWW.merge
  merge_comm := LWW.merge_comm
  merge_assoc := LWW.merge_assoc
  merge_idem := LWW.merge_idem

#eval merge (LWW.mk 3 10) (LWW.mk 5 7)`);
    md(r`
> [!mistake]
> The natural tie-break, "keep the second on a tie", is "keep the newer one" again, for those writes: not commutative. Two replicas that each received the other's write last would keep different values forever. Any rule that picks the same winner whichever comes first will do; "the larger value" is one.
`);
    lx(r`theorem three_replicas {α : Type} [Semilattice α] (a b c : α) :
    merge (merge a b) c = merge (merge c a) b := by`, r`Three replicas merge their states in two different orders. Prove they agree.`, r`  rw [merge_assoc, merge_comm b c, ← merge_assoc, merge_comm a c]`, [
      r`Rewrite the left side into the right with ‹merge_assoc› and ‹merge_comm›.`,
      r`‹merge (merge a b) c = merge a (merge b c) = merge a (merge c b) = merge (merge a c) b›, and then swap ‹a› and ‹c›.`,
    ]);
    sec("Exercises");
    ex("fold(M; 0, 2, 1, 0)", r`Merge the states $0, 2, 1, 0$ with $\max$.`, []);
    ex("join(R2, (1, 0), (0, 0))", r`Merge the records $(1, 0)$ and $(0, 0)$ field by field. Write the pair as ‹(x, y)›.`, [r`Take the larger value in each field.`]);
    md(r`
> [!summary]
> A merge that is a join can be applied in any grouping, any order and any number of times: replicas that exchange states converge. Maxima, unions, last-writer-wins registers and records of them are all joins, and the product proof is written once for every record.

Every merge so far was a join. A lattice also has meets, "what two states have in common", and the two operations need not get along. Next: when they do, and what that buys.
`);
  });

  add("07-distributive.chalk", "Distributive and Boolean lattices", "Does meet distribute over join? M₃ and N₅ as the witnesses, unique complements, and the Boolean lattices of sets and squarefree divisors.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Distributive and Boolean lattices");
    md(r`
> [!goal]
> Decide whether meet distributes over join, with the witness when it does not, and see why distributivity is what makes complements ("not $x$") unique.
`);
    md(r`For sets, $\cap$ distributes over $\cup$: $A \cap (B \cup C) = (A \cap B) \cup (A \cap C)$, the way $\times$ distributes over $+$. Every lattice has a meet and a join. Does the meet always distribute over the join?

> [!try]
> M₃ below has a bottom, three incomparable atoms $a, b, c$, and a top. Compute both sides of $a \wedge (b \vee c) = (a \wedge b) \vee (a \wedge c)$ by hand before running the check.
`);
    m("let M3 = poset({bot, a, b, c, top}; bot < a, bot < b, bot < c, a < top, b < top, c < top)");
    m("distributive(M3)", { work: true });
    md(r`The left side is $a \wedge \top = a$, the right $\bot \vee \bot = \bot$. The pentagon N₅ fails too:`);
    m("let N5 = poset({bot, p, q, r, top}; bot < p, bot < q, q < r, p < top, r < top)");
    m("distributive(N5)", { work: true });
    md(r`
> [!definition] Distributive lattice
> A lattice is **distributive** when $x \wedge (y \vee z) = (x \wedge y) \vee (x \wedge z)$ for all $x, y, z$ (the dual law then follows).
`);
    md(r`
> [!theorem] Birkhoff
> A lattice is distributive exactly when it contains neither M₃ nor N₅ as a sublattice. They are the witnesses every failure contains.
`);
    m("let D = divisors(12)");
    m("distributive(D)");
    sec("Complements");
    md(r`Why care? Distributivity is what makes "not $x$" mean one thing.`);
    md(r`
> [!definition] Complement
> In a lattice with $\bot$ and $\top$, a **complement** of $x$ is a $y$ with $x \vee y = \top$ and $x \wedge y = \bot$.
`);
    m("complement(M3, a)", { work: true });
    md(r`In M₃, $a$ has two complements, so "not $a$" is ambiguous. In a distributive lattice that cannot happen. If $y$ and $y'$ are both complements of $x$, then
$$y = y \wedge (x \vee y') = (y \wedge x) \vee (y \wedge y') = \bot \vee (y \wedge y') = y \wedge y',$$
and in the same way $y' = y \wedge y'$, so $y = y'$. Distributivity was used once, in the middle step: it is exactly what the uniqueness needs. Among the divisors of 12, complements are unique, but some elements have none:`);
    m("complement(D, 4)");
    m("complement(D, 2)");
    md(r`$2$ has no complement: $\operatorname{lcm}(2, y) = 12$ forces $4 \mid y$ and $3 \mid y$, so $y = 12$, and then $\gcd(2, 12) = 2$, not $1$.`);
    sec("Boolean lattices");
    md(r`
> [!definition] Boolean lattice
> A **Boolean lattice** is distributive and complemented: every element has a complement, and only one. The subsets of a set are the model: complement is set complement.
`);
    m("let P = subsets({x, y, z})");
    m("boolean(P)");
    m("let D30 = divisors(30)");
    m("boolean(D30)");
    m("complement(D30, 6)");
    md(r`The divisors of 30 are the subsets of $\{2, 3, 5\}$ in disguise: a squarefree number is the set of its primes.`);
    sec("In Lean");
    lx(r`theorem bool_distrib (a b c : Bool) : (a && (b || c)) = ((a && b) || (a && c)) := by`, r`Prove that the Booleans are distributive.`, r`  cases a <;> cases b <;> cases c <;> rfl`, [r`There are eight cases: ‹cases a <;> cases b <;> cases c›, and each is ‹rfl›.`]);
    sec("Exercises");
    ex("complement(M3, b)", r`List the complements of $b$ in M₃.`, [r`Which elements join with $b$ to $\top$ and meet it at $\bot$?`]);
    ex("boolean(D)", r`Are the divisors of 12 a Boolean lattice?`, [r`Does every element have a complement?`]);
    ex("complement(D30, 10)", r`List the complements of 10 among the divisors of 30.`, [r`$10 = 2 \cdot 5$: which primes are missing?`]);
    ex("complement(N5, p)", r`Predict first: are complements unique in the pentagon N₅? Then list the complements of $p$.`, [r`Try each element $y$: is $p \vee y = \top$ and $p \wedge y = \bot$?`, r`N₅ is not distributive, so nothing forces a single answer.`]);
    md(r`
> [!summary]
> Distributivity can fail, and M₃ and N₅ are why. It is what makes complements unique. Boolean lattices are distributive with complements; the subsets of a set, and the divisors of a squarefree number, are the examples.

Next, a small lattice with a job: the answers an access rule can give, and the ways a policy combines them.
`);
  });

  add("08-access-decisions.chalk", "Access decisions", "Combining permit and deny: deny-overrides and permit-overrides are joins, first-applicable is not commutative.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Access decisions");
    md(r`
> [!goal]
> Combine permit and deny the way access-control policies do, see which combining rules are semilattices (so rule order cannot matter) and which are not, and prove that adding a rule never turns a deny into a permit.
`);
    md(r`A file server checks a request against three rules. One says **permit**, one says **deny**, and one does not apply (**na**). Should it grant the request? Should the answer change if an administrator reorders the rules?

There is no single right answer: it is a choice, called a *combining algorithm*. The standard ones (XACML's, here without its error values) are operations on $\{\mathrm{na}, \mathrm{permit}, \mathrm{deny}\}$, so they are tables with laws, and lesson 5 says what to look for: if the operation is a semilattice, the decision cannot depend on the order or grouping of the rules.`);
    sec("Deny overrides");
    md(r`A deny anywhere wins; otherwise a permit; otherwise not applicable.`);
    m("let DO = op({na, permit, deny}; [na, permit, deny; permit, permit, deny; deny, deny, deny])");
    m("semilattice(DO)", { work: true });
    m("order(DO)", { work: true });
    m("identity(DO)");
    md(r`It is the join of the chain $\mathrm{na} < \mathrm{permit} < \mathrm{deny}$: a rule's decision can only push the result up, and a policy with no applicable rule says na.

> [!try]
> The second fold lists the same rules in another order. Predict its answer before running it.
`);
    m("fold(DO; permit, na, deny, permit)", { work: true });
    m("fold(DO; deny, permit, permit, na)");
    sec("Permit overrides");
    md(r`The same with the roles swapped: the join of $\mathrm{na} < \mathrm{deny} < \mathrm{permit}$.`);
    m("let PO = op({na, permit, deny}; [na, permit, deny; permit, permit, permit; deny, permit, deny])");
    m("semilattice(PO)");
    m("order(PO)");
    sec("First applicable");
    md(r`The first rule that applies decides. Associative and idempotent, but not commutative:`);
    m("let FA = op({na, permit, deny}; [na, permit, deny; permit, permit, permit; deny, deny, deny])");
    m("commutative(FA)", { work: true });
    m("fold(FA; na, permit, deny)", { work: true });
    m("fold(FA; na, deny, permit)", { work: true });
    md(r`
> [!mistake]
> With first-applicable, reordering two rules can turn a permit into a deny. That is not a bug in the algorithm: the order of the rules is part of the policy, and a tool that sorts or merges rule lists must keep it. With deny-overrides no order is part of the policy.
`);
    sec("In Lean");
    lean(r`inductive Decision where
  | na | permit | deny
  deriving Repr, DecidableEq

def denyOverrides : Decision → Decision → Decision
  | .deny, _ | _, .deny => .deny
  | .permit, _ | _, .permit => .permit
  | .na, .na => .na

def firstApplicable : Decision → Decision → Decision
  | .na, d => d
  | d, _ => d

theorem denyOverrides_comm (a b : Decision) : denyOverrides a b = denyOverrides b a := by
  cases a <;> cases b <;> rfl
theorem denyOverrides_assoc (a b c : Decision) :
    denyOverrides (denyOverrides a b) c = denyOverrides a (denyOverrides b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem denyOverrides_idem (a : Decision) : denyOverrides a a = a := by cases a <;> rfl

theorem firstApplicable_not_comm : ¬ ∀ a b, firstApplicable a b = firstApplicable b a := by
  intro h
  cases h .permit .deny

instance : Semilattice Decision where
  merge := denyOverrides
  merge_comm := denyOverrides_comm
  merge_assoc := denyOverrides_assoc
  merge_idem := denyOverrides_idem

/-- A policy's decision: its rules' decisions combined, starting from "not applicable". -/
def combine (ds : List Decision) : Decision := ds.foldl denyOverrides .na

#eval combine [.permit, .na, .deny, .permit]`);
    md(r`Under deny-overrides, adding a rule is monotone: it can only move the decision up the chain. In particular a deny stays a deny.`);
    lx(r`theorem deny_stays (ds : List Decision) (d : Decision) (h : combine ds = .deny) :
    combine (ds ++ [d]) = .deny := by`, r`Prove that adding a rule to a policy that denies keeps it denying.`, r`  simp only [combine, List.foldl_append, List.foldl_cons, List.foldl_nil] at *
  rw [h]
  cases d <;> rfl`, [
      r`Unfold ‹combine›: ‹List.foldl_append› splits the fold over ‹ds ++ [d]›.`,
      r`What is left is ‹denyOverrides (combine ds) d›; rewrite with ‹h›, then try each ‹d›.`,
    ]);
    sec("Exercises");
    ex("fold(DO; na, permit, na)", r`Under deny-overrides, what is the decision of rules that say na, permit, na?`, []);
    ex("fold(FA; permit, deny)", r`Under first-applicable, rules say permit then deny. What is the decision?`, []);
    ex("identity(PO)", r`Which decision is the identity of permit-overrides?`, [r`The one that never changes the result.`]);
    md(r`
> [!summary]
> Deny-overrides and permit-overrides are joins of a three-element chain, so a policy's decision under them does not depend on rule order. First-applicable is associative but not commutative: there the order of rules is part of the policy.

Here the lattice ordered the *answers* to a request. Next it orders the *data*: every value carries a security class, and information may only flow up.
`);
    md(r`
> [!note] A whole permission system
> [Modeling a system in Lean](#course=modeling) models a permission system whose keys have wildcards, where more specific keys win. Two equally specific keys that disagree need a combining rule like these, and it takes deny-overrides.
`);
  });

  add("09-information-flow.chalk", "Information flow", "Denning's lattice of security classes: data may only flow up, and a computation's output gets the join of its inputs' classes.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Information flow");
    md(r`
> [!goal]
> Label data with security classes, find the class a computed value must get, and check that every flow of information in a program goes up the lattice; then prove the rule for combining inputs.
`);
    md(r`A payroll program reads salaries, which are secret and about HR, builds a report from them, and writes a summary to a folder the finance team reads. Is that a leak? To answer, every value needs a label saying how sensitive it is, and labels need an order, "at least as sensitive as".

A label here has two parts: a level, low or high, and the set of categories the data is about, from $\{\mathrm{fin}, \mathrm{hr}\}$. One label is below another when it is below in both parts, so the labels are the product of a chain and a powerset:`);
    m("let Lv = poset({low, high}; low < high)");
    m("let Cat = subsets({fin, hr})");
    m("let SC = product(Lv, Cat)");
    m("lattice(SC)");
    md(r`
> [!definition] Security classes (Denning)
> A **security class** is a level and a set of categories, ordered componentwise: level by level, categories by inclusion. Information may flow from class $a$ to class $b$ only when $a \le b$.
`);
    sec("Combining inputs");
    md(r`
> [!try]
> A value is computed from a $(\mathrm{low}, \{\mathrm{fin}\})$ input and a $(\mathrm{high}, \{\})$ input. Which classes could it safely get? Which one should it get?

It may reveal something about each input, so its class must be at least each of theirs: an upper bound. Every upper bound is safe; the least one keeps the value as widely usable as possible. So a computed value gets the join of its inputs' classes:`);
    m("join(SC, (low, {fin}), (high, {}))", { work: true });
    m("join(SC, (high, {hr}), (low, {fin}))");
    sec("Checking flows");
    md(r`A program's flows form a relation: $x \to y$ when information about $x$ reaches $y$. It is secure when every flow goes up. The payroll program:`);
    m("let Fl = rel({salary, report, audit}; salary->report, report->audit)");
    m("secure(SC, Fl; salary->(high, {hr}), report->(high, {hr, fin}), audit->(low, {fin}))", { work: true });
    md(r`The audit summary is labelled $(\mathrm{low}, \{\mathrm{fin}\})$, strictly below the report it reads: the flow goes down, and the graph marks it. Raising the audit's class fixes it:`);
    m("secure(SC, Fl; salary->(high, {hr}), report->(high, {hr, fin}), audit->(high, {hr, fin}))");
    sec("Decisions and data: two lattices compared");
    md(r`
> [!note] The last lesson and this one
> Both use a lattice to make "more restrictive" precise, but they order different things. In access decisions the lattice orders the *answers* to one request, and combining rules is a join: the policy's answer can only move up as rules are added. Here the lattice orders the *data*, every value carries a class, and the policy is a condition on every flow: a monotone labelling. One decides a request; the other constrains a computation.
`);
    sec("In Lean");
    lean(r`/-- A security class: high or not, and two categories, each present or not. -/
structure SecClass where
  high : Bool
  fin  : Bool
  hr   : Bool
  deriving Repr, DecidableEq

/-- a may flow to b: componentwise, false below true. -/
def SecClass.le (a b : SecClass) : Bool := (!a.high || b.high) && (!a.fin || b.fin) && (!a.hr || b.hr)
def SecClass.join (a b : SecClass) : SecClass := ⟨a.high || b.high, a.fin || b.fin, a.hr || b.hr⟩

/-- The join is the least upper bound: data may flow from the join exactly when it may flow from both. -/
theorem join_le_iff (a b c : SecClass) : (a.join b).le c = (a.le c && b.le c) := by
  cases a; cases b; cases c
  rename_i a1 a2 a3 b1 b2 b3 c1 c2 c3
  cases a1 <;> cases a2 <;> cases a3 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases c1 <;> cases c2 <;> cases c3 <;> rfl`);
    lx(r`theorem join_flow_left (a b c : SecClass) (h : (a.join b).le c = true) : a.le c = true := by`, r`If a computation's output may flow to $c$, so may its first input.`, r`  rw [join_le_iff] at h
  exact (Bool.and_eq_true _ _ |>.mp h).1`, [r`Rewrite ‹h› with ‹join_le_iff›.`, r`‹Bool.and_eq_true› splits a conjunction of Booleans.`]);
    sec("Exercises");
    ex("join(SC, (low, {fin}), (high, {hr}))", r`What class does a value computed from $(\mathrm{low}, \{\mathrm{fin}\})$ and $(\mathrm{high}, \{\mathrm{hr}\})$ data get? Write it as ‹(level, {categories})›.`, [r`Join componentwise: the higher level, the union of the categories.`]);
    ex("le(SC, (high, {}), (low, {fin}))", r`May information flow from $(\mathrm{high}, \{\})$ to $(\mathrm{low}, \{\mathrm{fin}\})$? Answer ‹true› or ‹false›.`, [r`Compare the levels.`]);
    md(r`
> [!summary]
> Security classes form a product lattice; data flows only upward, a computation's output gets the join of its inputs' classes, and a program is secure when its labelling is monotone along every flow.

Security classes are a lattice we designed. Often there are two orders already, a fine one and a coarse one, and the question is how to translate between them as faithfully as possible. Next: Galois connections.
`);
  });

  add("10-galois.chalk", "Galois connections and closure operators", "Best approximations between a fine order and a coarse one, the closure operators they make, and the concept lattice of a formal context.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Galois connections and closure operators");
    md(r`
> [!goal]
> Find the best approximation of an element of one order in another, recognise the pattern as a Galois connection, and see the closure operator it makes; then build the concept lattice of a small formal context.
`);
    md(r`A ruler is marked only at the even lengths $0, 2, 4, 6$, read as $0, 1, 2, 3$. A length $x$ from $0$ to $6$ has to be reported as one reading $y$, and the reading must never understate it: $x \le 2y$. Several readings are safe. The best is the least of them, $\lceil x/2 \rceil$.

> [!try]
> For which readings $y$ is $\lceil x/2 \rceil \le y$? Compare them with the safe readings.

They are the same: $\lceil x / 2 \rceil \le y$ exactly when $x \le 2y$. That one equivalence says everything about $\lceil x/2 \rceil$: it is safe (take $y = \lceil x/2 \rceil$), and it is below every safe reading.`);
    md(r`
> [!definition] Galois connection
> Monotone maps $f : P \to Q$ and $g : Q \to P$ form a **Galois connection** when $f(x) \le y \iff x \le g(y)$ for all $x$ and $y$. Then $f(x)$ is the best approximation of $x$ in $Q$ from above, as $g$ judges it: the least $y$ with $x \le g(y)$.
`);
    m("let C7 = chain(7)");
    m("let C4 = chain(4)");
    m("let half = map(C7, C4; 0->0, 1->1, 2->1, 3->2, 4->2, 5->3, 6->3)");
    m("let dbl = map(C4, C7; 0->0, 1->2, 2->4, 3->6)");
    m("galois(C7, C4, half, dbl)", { work: true });
    md(r`
> [!mistake]
> The first guess at "halve" is often to round down. It understates: a length of $1$ would read $0$. The check names that pair.
`);
    m("let flo = map(C7, C4; 0->0, 1->0, 2->1, 3->1, 4->2, 5->2, 6->3)");
    m("galois(C7, C4, flo, dbl)", { work: true });
    md(r`Rounding down has its own job: it is the best approximation from *below*. The largest reading that never overstates $x$ is $\lfloor x/2 \rfloor$, since $2y \le x \iff y \le \lfloor x/2 \rfloor$: doubling and rounding down form a Galois connection the other way round.`);
    m("galois(C4, C7, dbl, flo)");
    sec("Round trips are closures");
    md(r`Measure, then read back the length the reading stands for: $x \mapsto 2\lceil x/2 \rceil$, which rounds up to an even length. It never goes down, it is monotone, and doing it twice is doing it once.`);
    m("let even = map(C7; 1->2, 3->4, 5->6)");
    m("closureop(C7, even)", { work: true });
    m("fixpoints(C7, even)");
    md(r`
> [!definition] Closure operator
> A map $c$ on a poset is a **closure operator** when it is **extensive** ($x \le c(x)$), **monotone**, and **idempotent** ($c(c(x)) = c(x)$). Its fixed points are the **closed** elements.
`);
    md(r`For every Galois connection, $g \circ f$ is a closure operator on $P$. Here the closed elements are the even lengths, the ones the ruler states exactly. Closure operators also turn up on their own. On the divisors of 12, sending $3$ up to $6$ is one; sending $2$ down to $1$ is not, since a closure never goes down:`);
    m("let D = divisors(12)");
    m("let cl = map(D; 3->6)");
    m("closureop(D, cl)");
    m("let bad = map(D; 2->1)");
    m("closureop(D, bad)", { work: true });
    sec("Formal concept analysis");
    md(r`
> [!definition] Formal context, concept
> A **context** lists objects, attributes, and which object has which. A **concept** is a set of objects and a set of attributes that determine each other: exactly the objects having all those attributes, and exactly the attributes they all share. Ordered by their objects, the concepts form a complete lattice.
`);
    m("let A = context({duck, eagle, dog, bat}, {flies, mammal, bird}; duck->flies, duck->bird, eagle->flies, eagle->bird, dog->mammal, bat->flies, bat->mammal)");
    m("concepts(A)", { work: true });
    md(r`The two maps "the attributes these objects share" and "the objects having these attributes" form a Galois connection (one that reverses the order: more objects share fewer attributes), and the concepts are its closed pairs. The bat sits below both "flies" and "mammal": the lattice finds the category nobody named.`);
    sec("In Lean");
    lean(r`structure GaloisConnection {α β : Type} [PartialOrder α] [PartialOrder β] (f : α → β) (g : β → α) : Prop where
  gc : ∀ (a : α) (b : β), f a ≤ b ↔ a ≤ g b`);
    lx(r`theorem GaloisConnection.le_gf {α β : Type} [PartialOrder α] [PartialOrder β] {f : α → β} {g : β → α}
    (h : GaloisConnection f g) (a : α) : a ≤ g (f a) := by`, r`Prove that $g \circ f$ is extensive.`, r`  exact (h.gc a (f a)).mp (le_refl (f a))`, [r`Use the connection with $b = f(a)$.`, r`‹le_refl (f a)› proves ‹f a ≤ f a›.`]);
    lean(r`theorem GaloisConnection.fg_le {α β : Type} [PartialOrder α] [PartialOrder β] {f : α → β} {g : β → α}
    (h : GaloisConnection f g) (b : β) : f (g b) ≤ b :=
  (h.gc (g b) b).mpr (le_refl (g b))

theorem GaloisConnection.monotone_f {α β : Type} [PartialOrder α] [PartialOrder β] {f : α → β} {g : β → α}
    (h : GaloisConnection f g) : Monotone f where
  map_le a a' haa := (h.gc a (f a')).mpr (le_trans _ _ _ haa (h.le_gf a'))`);
    sec("Exercises");
    ex("galois(C4, C7, dbl, half)", r`Doubling is the lower partner of rounding down. Is it also the lower partner of rounding up: is ‹galois(C4, C7, dbl, half)› true? Answer ‹true› or ‹false›.`, [r`Try $x = 1$, $y = 1$: is $2 \cdot 1 \le 1$? Is $1 \le \lceil 1/2 \rceil$?`]);
    ex("fixpoints(D, cl)", r`List the closed elements of ‹cl›, the closure that sends $3$ to $6$.`, [r`Every element ‹cl› does not move.`]);
    md(r`
> [!summary]
> A Galois connection pairs each element with its best approximation in another order, $f(x) \le y \iff x \le g(y)$; composing the two maps gives a closure operator, which adds what is forced and then stops. Formal concept analysis is a Galois connection between objects and attributes, and its closed pairs are a lattice of concepts.

Computing a closure in practice means applying a step until it adds nothing. Next: that loop, and why it stops.
`);
  });

  add("11-fixed-points-in-practice.chalk", "Fixed points in practice", "Apply until nothing changes: reachability as a least fixed point, why start at the bottom, and why the iteration stops.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Fixed points in practice");
    md(r`
> [!goal]
> Recognise "apply until nothing changes" as computing a least fixed point, compute one on a lattice of sets, and see why it stops and why it finds exactly what is forced.
`);
    md(r`Which pages can a crawler reach from the home page? Which facts follow from a set of rules? Which variables might be unset at some line of a program? The algorithm is the same loop each time: start with what you know, apply the step, add what it gives, and stop when it gives nothing new. Lesson 4 said when such a loop stops and what it finds. Here it is at work.`);
    sec("Reachability");
    md(r`The nodes reachable from $a$ in the graph $a \to b \to c$, $d \to a$ are the least set $S$ with $a \in S$ and closed under successors: the least fixed point of $f(S) = \{a\} \cup S \cup \mathrm{succ}(S)$ on the subsets of $\{a, b, c, d\}$.`);
    m("let P4 = subsets({a, b, c, d})");
    m(`let reach = map(P4; ${reachMap})`);
    m("monotone(P4, reach)");
    md(r`
> [!try]
> Step through the iteration. Before each step, say which nodes the next set adds.
`);
    m("lfp(P4, reach)", { step: 0 });
    md(r`Each step adds one more layer of successors: $\varnothing$, $\{a\}$, $\{a, b\}$, $\{a, b, c\}$, and then nothing changes. $d$ is not reachable from $a$.`);
    sec("Why start at the bottom");
    md(r`The reachable set is a fixed point: the step adds nothing to it. It is not the only one.`);
    m("fixpoints(P4, reach)");
    m("gfp(P4, reach)", { work: true });
    md(r`$\{a, b, c, d\}$ is closed under successors too: no edge leads out of it. Iterating down from the top stops there at once, and the answer contains $d$, which is not reachable. The least fixed point contains only what is forced, and starting from $\bot$ is what finds it: every set in the chain from $\bot$ is below every fixed point, so the chain cannot overshoot.`);
    sec("Why it stops");
    md(r`
> [!theorem] The ascending chain condition
> If every increasing chain $x_0 \le x_1 \le \cdots$ in a lattice with a bottom is eventually constant (always true on a finite lattice), then iterating a monotone $f$ from $\bot$ reaches a fixed point after finitely many steps, and it is the least one.
`);
    md(r`On the subsets of an $n$-element set a strictly increasing chain has at most $n + 1$ sets, so the iteration takes at most $n$ steps that change anything. In Lean, every iterate is below every fixed point above the start:`);
    lx(r`theorem iter_le_of_fixed {α : Type} [PartialOrder α] {f : α → α} (hf : Monotone f) {a x : α}
    (ha : a ≤ x) (hx : f x = x) : ∀ n, iter f n a ≤ x := by`, r`Prove that every iterate of $f$ from $a$ stays below a fixed point $x$ above $a$.`, r`  intro n
  induction n with
  | zero => exact ha
  | succ n ih =>
    show f (iter f n a) ≤ x
    rw [← hx]
    exact hf.map_le _ _ ih`, [
      r`Induction on ‹n›. The base case is ‹ha›.`,
      r`For ‹n + 1›, the goal is ‹f (iter f n a) ≤ x›; rewrite ‹x› as ‹f x› and use monotonicity on the hypothesis.`,
    ]);
    sec("Exercises");
    m(`let R3 = map(P4; ${reachFromD})`);
    ex("lfp(P4, R3)", r`‹R3› is the reachability step from $d$. What can $d$ reach? Write the set, such as ‹{a, b}›.`, [r`Iterate from the empty set: $\{d\}$ first.`]);
    ex("fixpoints(P4, R3)", r`List every fixed point of ‹R3›, as a set of sets. Why is there only one this time?`, [r`A fixed point contains $d$ and is closed under successors.`, r`From $d$ every node is reachable, so the only such set is all of them: ‹{{a,b,c,d}}›.`]);
    md(r`
> [!summary]
> "Apply until nothing changes" computes a least fixed point when the step is monotone and starts from the bottom. On a finite lattice it always stops, and what it finds is the smallest solution: everything forced, nothing more. Starting from the top finds the greatest, which can contain things nothing forced.

That was one set and one step. Next: many cells, each holding part of an answer, and many small steps reading and writing them, in whatever order a scheduler picks.
`);
  });

  add("12-propagators.chalk", "The propagator model", "Cells that only gain information, in a lattice; propagators as monotone functions between them; why the answer does not depend on the schedule.", ({ sec, md, m, ex, lean, lx }) => {
    sec("The propagator model");
    md(r`
> [!goal]
> Model partial information as a lattice and computations as monotone propagators, and see why a network's answer does not depend on the order things run in, and why a propagator must never guess.
`);
    md(r`Three numbers are tied by $x + y = z$. One source says $x = 3$, another says $z = 10$. Three small computations can each fill in one number from the other two, and a scheduler runs them in whatever order it likes, perhaps in parallel, perhaps one of them twice. How do we make sure the answer does not depend on the schedule?

The idea of the propagator model: a place that holds a value, a **cell**, never forgets. It holds what is known so far, and new information is merged in, never written over. The simplest lattice of information about a number: nothing known, one of the values, or a contradiction.`);
    m("let F = poset({unknown, 1, 2, 3, conflict}; unknown < 1, unknown < 2, unknown < 3, 1 < conflict, 2 < conflict, 3 < conflict)");
    m("lattice(F)");
    m("join(F, unknown, 2)", { work: true });
    md(r`
> [!try]
> One computation writes $2$ to a cell and another writes $3$. Overwriting keeps whichever ran last. What does merging give, in each order?
`);
    m("join(F, 2, 3)", { work: true });
    m("join(F, 3, 2)");
    md(r`Either order gives ‹conflict›: the disagreement is reported, not decided by the schedule.`);
    md(r`
> [!definition] Cells and propagators
> A **cell** holds what is known so far about a value, an element of a lattice ordered by information. New information is **merged** in with the join, so a cell's content only rises. A **propagator** reads cells and writes its conclusions to another cell; a network runs propagators until nothing changes.
`);
    sec("Propagators are monotone");
    md(r`A propagator must say at least as much when it knows more. "Add one" is monotone; "guess 1 when nothing is known" is not, because learning that the value is 2 would make it take its answer back.`);
    m("let inc = map(F; 1->2, 2->3, 3->conflict)");
    m("monotone(F, inc)");
    m("let guess = map(F; unknown->1)");
    m("monotone(F, guess)", { work: true });
    md(r`
> [!theorem] Networks of monotone propagators converge
> Cells only rise under merges, and a monotone propagator's output only rises as its inputs rise. If every propagator keeps getting its turn, then on a lattice with no infinite ascending chains the network reaches a state that no propagator changes; that state is the least one, above the starting contents, that every propagator leaves alone, so it is the same whatever order the propagators ran in.
`);
    md(r`The argument is lesson 11's: every state the network passes through is below every state that all propagators leave alone, so whichever order it climbs in, it stops at the least of them. A guessing propagator breaks this. Run it before the real value $2$ arrives, and the cell becomes $1$ and then ‹conflict›; run it after, and it leaves the $2$ alone. The answer depends on the schedule, which is exactly what monotonicity rules out.`);
    sec("In Lean");
    lean(r`/-- What a cell knows: nothing yet, a value, or a contradiction. -/
inductive Flat (α : Type) where
  | unknown
  | known (a : α)
  | conflict
  deriving Repr, DecidableEq

def Flat.merge {α : Type} [DecidableEq α] : Flat α → Flat α → Flat α
  | .unknown, x => x
  | x, .unknown => x
  | .known a, .known b => if a = b then .known a else .conflict
  | _, _ => .conflict

instance {α : Type} [DecidableEq α] : Semilattice (Flat α) where
  merge := Flat.merge
  merge_comm a b := by
    cases a <;> cases b <;> simp only [Flat.merge]
    rename_i x y
    by_cases h : x = y
    · subst h; rfl
    · simp [h, Ne.symm h]
  merge_assoc a b c := by
    cases a <;> cases b <;> cases c <;> simp only [Flat.merge]
    all_goals first
      | rfl
      | (rename_i x y z
         by_cases h1 : x = y <;> by_cases h2 : y = z <;> simp_all)
      | (rename_i x y
         by_cases h1 : x = y <;> simp_all)
  merge_idem a := by cases a <;> simp [Flat.merge]

instance {α : Type} [ToString α] : ToString (Flat α) where
  toString
    | .unknown => "?"
    | .known a => toString a
    | .conflict => "conflict"

/-- The information order: unknown below everything, conflict above everything. -/
def Flat.below {α : Type} : Flat α → Flat α → Prop
  | .unknown, _ => True
  | _, .conflict => True
  | .known a, .known b => a = b
  | _, _ => False

/-- Addition, on what is known: a sum needs both summands. -/
def Flat.add : Flat Nat → Flat Nat → Flat Nat
  | .known a, .known b => .known (a + b)
  | .conflict, _ | _, .conflict => .conflict
  | _, _ => .unknown

#eval (merge (Flat.known 3) .unknown, merge (Flat.known 3) (Flat.known 4))`);
    lx(r`theorem Flat.add_mono (a a' b b' : Flat Nat) (ha : a.below a') (hb : b.below b') :
    (Flat.add a b).below (Flat.add a' b') := by`, r`Prove that addition is a monotone propagator: knowing more about the summands never makes it know less about the sum.`, r`  cases a <;> cases a' <;> cases b <;> cases b' <;> simp_all [Flat.add, Flat.below]`, [
      r`Case on all four arguments: ‹cases a <;> cases a' <;> cases b <;> cases b'›.`,
      r`Each case unfolds with ‹simp_all [Flat.add, Flat.below]›.`,
    ]);
    sec("Exercises");
    ex("join(F, 1, 1)", r`Merge the information "the value is 1" with itself.`, []);
    ex("monotone(F, guess)", r`Is guessing a monotone propagator? Answer ‹true› or ‹false›.`, [r`Compare what it says about ‹unknown› and about ‹2›.`]);
    md(r`
> [!summary]
> Partial information is a lattice; merging is the join; propagators are monotone maps. A network of them converges to the least state that every propagator leaves alone, whatever order they run in, and a propagator that guesses breaks that.

Next: such a network, running, in Lean.
`);
  });

  add("13-propagator-network.chalk", "A propagator network in Lean", "Mutable cells that only grow, a scheduler that runs to quiescence, and a constraint that runs in every direction.", ({ sec, md, lean, lx }) => {
    sec("A propagator network in Lean");
    md(r`
> [!goal]
> Build a running propagator network in Lean: cells as references that merge, propagators as small programs, and a loop that runs them until nothing changes.
`);
    md(r`Lesson 12 argued that a network of monotone propagators on a lattice without infinite ascending chains stops, and that its answer does not depend on the schedule. Here is one to run. It takes three pieces: a cell, a propagator, and a scheduler.

A cell is a mutable reference whose writes merge. Writing reports whether the content changed, which is how the scheduler knows when to stop.`);
    lean(r`/-- A cell: a mutable reference that only ever grows, by merging. -/
structure Cell (α : Type) where
  ref : IO.Ref α

def Cell.new {α : Type} (init : α) : IO (Cell α) := do
  return ⟨← IO.mkRef init⟩

def Cell.read {α : Type} (c : Cell α) : IO α := c.ref.get

/-- Merge new information into a cell, and say whether it changed. -/
def Cell.write {α : Type} [Semilattice α] [DecidableEq α] (c : Cell α) (v : α) : IO Bool := do
  let old ← c.ref.get
  let new := merge old v
  if new = old then return false
  c.ref.set new
  return true

/-- A propagator reads some cells and writes one; it says whether it changed anything. -/
abbrev Propagator := IO Bool

/-- Run every propagator until a whole round changes nothing; the number of rounds. -/
def runToFixpoint (ps : List Propagator) : IO Nat := do
  let mut rounds := 0
  let mut changed := true
  while changed do
    changed := false
    rounds := rounds + 1
    for p in ps do
      if ← p then changed := true
  return rounds`);
    sec("A constraint in every direction");
    md(r`$x + y = z$ is three propagators: one computes $z$ from $x$ and $y$, the others compute $x$ or $y$ from the rest. Whichever two values become known, the third follows.`);
    lean(r`/-- Subtraction, on what is known; a negative difference is a contradiction. -/
def Flat.sub : Flat Nat → Flat Nat → Flat Nat
  | .known t, .known a => if a ≤ t then .known (t - a) else .conflict
  | .conflict, _ | _, .conflict => .conflict
  | _, _ => .unknown

/-- x + y = z, in every direction it can be read. -/
def sumConstraint (x y z : Cell (Flat Nat)) : List Propagator :=
  [ do z.write (Flat.add (← x.read) (← y.read)),
    do y.write (Flat.sub (← z.read) (← x.read)),
    do x.write (Flat.sub (← z.read) (← y.read)) ]

def sumExample : IO Unit := do
  let x ← Cell.new (Flat.known 3)
  let y ← Cell.new (Flat.unknown : Flat Nat)
  let z ← Cell.new (Flat.known 10)
  let rounds ← runToFixpoint (sumConstraint x y z)
  IO.println s!"x = {← x.read}, y = {← y.read}, z = {← z.read}  ({rounds} rounds)"

#eval sumExample`);
    md(r`
> [!try]
> Edit the Lean above and predict before each run.
> - Reverse the list in ‹sumConstraint›. Does the answer change?
> - Start $z$ at ‹Flat.known 2› instead. The subtraction $2 - 3$ is impossible: where does the contradiction end up, and does the network still stop?
`);
    md(r`
> [!note] Why the lattice is load-bearing
> The loop stops because each write either changes nothing or moves a cell up the flat lattice, where no chain has more than three elements. It gives the same answer in any order because merges are joins and the propagators are monotone. Replace the merge with "overwrite" and both guarantees are gone: two propagators that disagree could overwrite each other forever, and which one wrote last would decide the answer.
`);
    sec("Exercises");
    lx(r`theorem Flat.below_merge (a b : Flat Nat) : a.below (merge a b) := by`, r`Prove that merging never loses information: a cell's old content is below its new one.`, r`  cases a <;> cases b <;> simp [merge, Flat.merge, Flat.below]
  rename_i x y
  by_cases h : x = y <;> simp [h]`, [
      r`Case on both arguments and unfold: ‹simp [merge, Flat.merge, Flat.below]›.`,
      r`One case is left, two known values: split on whether they are equal.`,
    ]);
    md(r`
> [!summary]
> A propagator network is cells that merge, propagators that read and write them, and a loop that runs until quiescence. Monotone propagators over a lattice of finite height make the loop stop, and make its answer independent of the order things run in.

The flat lattice knows a number exactly or not at all. Often what we know is a range, "between 1 and 5". Next: intervals.
`);
  });

  add("14-intervals.chalk", "The interval lattice", "Bounds on a number as partial information: intersection as the merge, interval arithmetic propagators, and what a contradiction does to termination.", ({ sec, md, m, ex, lean, lx }) => {
    sec("The interval lattice");
    md(r`
> [!goal]
> Represent partial knowledge of a number as an interval, merge intervals by intersecting them, propagate bounds through arithmetic, and see where termination needs care.
`);
    md(r`$x$ is between $1$ and $5$, $y$ between $2$ and $3$, and $x + y$ is between $0$ and $6$. What do you know about $x$?

> [!try]
> Work it out by hand before reading on.

Two steps do it. $x + y \ge 1 + 2 = 3$, so $x + y$ is between $3$ and $6$; then $x = (x + y) - y \le 6 - 2 = 4$. No number was ever known exactly, only bounds, and each step narrowed one. "The value is between 1 and 5" is partial information: more than "unknown", less than "it is 3". Two such facts about one number merge into their **intersection**, and an empty intersection is a contradiction. Ordered by information, smaller intervals are higher.`);
    md(r`On the integers $0$ to $2$ (write ‹i01› for $[0, 1]$):`);
    m("let I = poset({i02, i01, i12, i00, i11, i22, empty}; i02 < i01, i02 < i12, i01 < i00, i01 < i11, i12 < i11, i12 < i22, i00 < empty, i11 < empty, i22 < empty)");
    m("lattice(I)");
    m("join(I, i01, i12)", { work: true });
    m("join(I, i00, i22)", { work: true });
    md(r`The meet goes the other way: what two facts have in common, the smallest interval containing both.`);
    m("meet(I, i00, i22)");
    sec("In Lean");
    lean(r`/-- What is known about a number: it lies between lo and hi. -/
structure Ival where
  lo : Int
  hi : Int
  deriving Repr, DecidableEq

instance : ToString Ival := ⟨fun a => if a.hi < a.lo then "empty" else s!"[{a.lo}, {a.hi}]"⟩

/-- Merging two facts about one number: both hold, so it lies in the intersection. -/
def Ival.merge (a b : Ival) : Ival := ⟨max a.lo b.lo, min a.hi b.hi⟩

instance : Semilattice Ival where
  merge := Ival.merge
  merge_comm a b := by simp only [Ival.merge, Ival.mk.injEq]; omega
  merge_assoc a b c := by simp only [Ival.merge, Ival.mk.injEq]; omega
  merge_idem a := by simp only [Ival.merge]; cases a; simp only [Ival.mk.injEq]; omega

def Ival.add (a b : Ival) : Ival := ⟨a.lo + b.lo, a.hi + b.hi⟩
def Ival.sub (a b : Ival) : Ival := ⟨a.lo - b.hi, a.hi - b.lo⟩

/-- a says at least as much as b: it is inside it. -/
def Ival.within (a b : Ival) : Prop := b.lo ≤ a.lo ∧ a.hi ≤ b.hi`);
    md(r`The same three propagators as for $x + y = z$, now on intervals. Bounds flow in every direction until they stop narrowing:`);
    lean(r`def ivalSum (x y z : Cell Ival) : List Propagator :=
  [ do z.write (Ival.add (← x.read) (← y.read)),
    do y.write (Ival.sub (← z.read) (← x.read)),
    do x.write (Ival.sub (← z.read) (← y.read)) ]

def ivalExample : IO Unit := do
  let x ← Cell.new (⟨1, 5⟩ : Ival)
  let y ← Cell.new (⟨2, 3⟩ : Ival)
  let z ← Cell.new (⟨0, 6⟩ : Ival)
  let rounds ← runToFixpoint (ivalSum x y z)
  IO.println s!"x ∈ {← x.read}, y ∈ {← y.read}, z ∈ {← z.read}  ({rounds} rounds)"

#eval ivalExample`);
    md(r`The network repeats the reasoning above: $z$ narrows to $[3, 6]$, then $x$ to $[1, 4]$, and $y$ stays $[2, 3]$.`);
    lx(r`theorem Ival.add_mono (a a' b b' : Ival) (ha : a.within a') (hb : b.within b') :
    (Ival.add a b).within (Ival.add a' b') := by`, r`Prove that interval addition is monotone: narrower summands give a narrower sum.`, r`  simp only [Ival.within, Ival.add] at *
  omega`, [r`Unfold ‹Ival.within› and ‹Ival.add› everywhere with ‹simp only›; what is left is linear arithmetic.`]);
    sec("When a contradiction never settles");
    md(r`Lesson 13's loop stopped because the flat lattice has no long chains. ‹Ival› has infinitely many ways to be empty: ‹⟨5, 3⟩› and ‹⟨6, 3⟩› are different values that both mean "no number", and the second is above the first. Give the network a contradiction, $x = 5$ and $y = 5$ but $x + y = 0$, and watch $x$'s raw bounds round by round:`);
    lean(r`/-- x = 5 and y = 5, but x + y = 0: four rounds of the propagators, and x's bounds after each. -/
def ivalContradiction : IO Unit := do
  let x ← Cell.new (⟨5, 5⟩ : Ival)
  let y ← Cell.new (⟨5, 5⟩ : Ival)
  let z ← Cell.new (⟨0, 0⟩ : Ival)
  for round in [1, 2, 3, 4] do
    for p in ivalSum x y z do
      let _ ← p
    let v ← x.read
    IO.println s!"round {round}: x = ⟨{v.lo}, {v.hi}⟩, which is {v}"

#eval ivalContradiction`);
    md(r`
> [!mistake]
> Every round changes the cells, so ‹runToFixpoint› on this network would never return, although every cell has meant "empty" since the first round. The fix is to make all empty intervals one element, a single top, as ‹Flat› has a single ‹conflict›. Then a cell that starts with finite bounds can narrow only finitely often, and the loop stops. Termination comes from the lattice, so a lattice with infinite ascending chains needs this care, or the *widening* operators of static analysis, which jump ahead to a bound instead of creeping towards it.
`);
    sec("Exercises");
    ex("join(I, i02, i12)", r`Merge $[0, 2]$ with $[1, 2]$. Answer with the element's name.`, [r`Intersect them.`]);
    ex("join(I, i01, i22)", r`Merge $[0, 1]$ with $[2, 2]$.`, [r`Do they overlap?`]);
    md(r`
> [!summary]
> Intervals are partial information about numbers; merging is intersection, and an empty one is a contradiction. Interval arithmetic gives monotone propagators, so a network of them narrows every bound as far as the constraints force. When the constraints are consistent it stops; a contradiction stops only once every empty interval is the same element.

A Sudoku square is not a number to bound but a choice among a few digits, and what we know of it is the set of digits still possible. Next, and last: two capstones.
`);
    md(r`
> [!note] Application: version ranges
> A package manager's version constraints are intervals too, of versions. [Version ranges](#course=order-lattices&lesson=14&app=1), an optional notebook beside this lesson, merges constraints, finds conflicts, and builds a small resolver in Lean.
`);
  });

  app("14a-version-ranges.chalk", "Version ranges", "A package manager's version constraints as intervals of versions: versions in lexicographic order, constraints merged by intersecting them, a conflict as an empty merge, and a resolver in Lean.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Version ranges");
    md(r`
> [!goal]
> Read a package manager's version constraints as intervals of versions, combine several by merging them, recognise a conflict as an empty merge, and pick a version as a resolver does.
`);
    md(r`An application of lesson 14, outside the course's order: nothing later depends on it. It uses the lesson's intervals and lesson 5's ‹Semilattice› in Lean, and one new engine command, ‹lex›.`);
    md(r`A library is published in versions written ‹major.minor.patch›, such as ‹1.4.2›. By convention (semantic versioning) a new major version may break the programs that use the library, a new minor one adds features, and a new patch only fixes bugs. So a project does not name one version of each library it needs; it states a **constraint**, a set of versions it will accept:

- ‹^1.2.0›: any version from ‹1.2.0› on with the same major version, so ‹1.9.3› but not ‹2.0.0›;
- ‹~1.4.2›: any version from ‹1.4.2› on with the same minor version, so ‹1.4.9› but not ‹1.5.0›;
- ‹>=1.3.0 <1.6.0›: the versions between, written out.

The project's dependencies need libraries too, each with constraints of its own, and the package manager must install one version of the library that meets them all. That is lesson 14's question about a number known only by its bounds, asked of versions.`);
    sec("How versions compare");
    md(r`
> [!try]
> Is ‹1.9.0› older than ‹2.0.0›? Its minor part, 9, is larger than 0. Compare the two parts the way the engine's ‹product› does, both at once, and see what you get.
`);
    md(r`Versions with two parts, the major and the minor each from 0 to 2, compared part by part:`);
    m("let W = product(chain(3), chain(3))");
    m("le(W, (1, 2), (2, 0))");
    md(r`In the product order ‹1.2› and ‹2.0› are **incomparable**: neither is below the other, since one is ahead in each part. A resolver cannot work with that; it must be able to say which of two versions is newer. Versions compare as words in a dictionary do: the major part decides, and the minor part counts only when the majors are equal. That is the **lexicographic order**, ‹lex›:`);
    m("let V = lex(chain(3), chain(3))");
    m("le(V, (1, 2), (2, 0))");
    md(r`The same nine versions, now in a single chain: any two compare. With three parts, nest it, and the elements are pairs of a pair and a number:`);
    m("le(lex(lex(chain(2), chain(2)), chain(2)), ((0, 1), 1), ((1, 0), 0))");
    md(r`
> [!definition] Lexicographic order
> $(a, c) \le (b, d)$ when $a < b$, or $a = b$ and $c \le d$. The first coordinate decides, and the second only breaks a tie. Of two chains it makes a chain, so every two versions compare, and a set of versions has a newest.
`);
    sec("Constraints are intervals");
    md(r`On a chain every constraint above is an **interval**, with the lower end included and the upper one left out: ‹^1.2.0› is $[1.2.0,\ 2.0.0)$, ‹~1.4.2› is $[1.4.2,\ 1.5.0)$. (Versions before ‹1.0.0› count as unstable, so ‹^0.2.3› keeps the minor part too: $[0.2.3,\ 0.3.0)$.) Each constraint is partial information about the version that will be installed, and as in lesson 14 two of them merge into their **intersection**: the larger lower end and the smaller upper end. An empty intersection is a **conflict**: no version meets both.`);
    md(r`
> [!mistake]
> Lesson 14 orders intervals by information, so the merge is a join there, and a smaller interval is higher. Ordered by inclusion instead, as sets of versions, the same intersection is a meet. It is one operation either way; only the picture is upside down.
`);
    md(r`In Lean, versions compare lexicographically, and a range is its two ends:`);
    lean(r`/-- A version, major.minor.patch. -/
structure Ver where
  major : Nat
  minor : Nat
  patch : Nat
  deriving Repr, DecidableEq

instance : ToString Ver := ⟨fun v => s!"{v.major}.{v.minor}.{v.patch}"⟩

/-- Versions compare as words in a dictionary do: by major, then minor, then patch. -/
def Ver.le (a b : Ver) : Prop :=
  a.major < b.major ∨ (a.major = b.major ∧ (a.minor < b.minor ∨ (a.minor = b.minor ∧ a.patch ≤ b.patch)))

instance (a b : Ver) : Decidable (a.le b) := by unfold Ver.le; infer_instance

/-- a comes strictly before b. -/
def Ver.lt (a b : Ver) : Prop := ¬ b.le a

instance (a b : Ver) : Decidable (a.lt b) := by unfold Ver.lt; infer_instance

def Ver.max (a b : Ver) : Ver := if a.le b then b else a
def Ver.min (a b : Ver) : Ver := if a.le b then a else b

/-- The versions from lo, included, up to hi, left out. -/
structure VRange where
  lo : Ver
  hi : Ver
  deriving Repr, DecidableEq

def VRange.has (r : VRange) (v : Ver) : Prop := r.lo.le v ∧ v.lt r.hi
instance (r : VRange) (v : Ver) : Decidable (r.has v) := by unfold VRange.has; infer_instance

/-- No version is in it. -/
def VRange.empty (r : VRange) : Prop := ¬ r.lo.lt r.hi
instance (r : VRange) : Decidable r.empty := by unfold VRange.empty; infer_instance

instance : ToString VRange := ⟨fun r => if r.empty then "no version" else s!">={r.lo} <{r.hi}"⟩

/-- ^v: from v on, the same major version (for 0.x, the same minor; for 0.0.x, only that patch). -/
def caret (v : Ver) : VRange :=
  if v.major > 0 then ⟨v, ⟨v.major + 1, 0, 0⟩⟩
  else if v.minor > 0 then ⟨v, ⟨0, v.minor + 1, 0⟩⟩
  else ⟨v, ⟨0, 0, v.patch + 1⟩⟩

/-- ~v: from v on, the same minor version. -/
def tilde (v : Ver) : VRange := ⟨v, ⟨v.major, v.minor + 1, 0⟩⟩

/-- Both constraints at once: the larger lower end and the smaller upper end. -/
def VRange.merge (r s : VRange) : VRange := ⟨r.lo.max s.lo, r.hi.min s.hi⟩

#eval toString ((caret ⟨1, 2, 0⟩).merge (tilde ⟨1, 4, 2⟩))
#eval toString ((caret ⟨1, 2, 0⟩).merge (caret ⟨2, 0, 0⟩))`);
    md(r`That the merge is the right operation is a theorem: a version is in the merged range exactly when it meets both constraints. And an empty range has no version in it, so a conflict found by merging is a real one.`);
    lean(r`theorem Ver.max_le_iff (a b v : Ver) : (a.max b).le v ↔ a.le v ∧ b.le v := by
  unfold Ver.max; split <;> (simp only [Ver.le] at *; omega)

theorem Ver.lt_min_iff (v a b : Ver) : v.lt (a.min b) ↔ v.lt a ∧ v.lt b := by
  unfold Ver.min; split <;> (simp only [Ver.lt, Ver.le] at *; omega)

theorem VRange.has_merge (r s : VRange) (v : Ver) : (r.merge s).has v ↔ r.has v ∧ s.has v := by
  simp only [VRange.has, VRange.merge, Ver.max_le_iff, Ver.lt_min_iff]
  exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, c⟩, b, d⟩, fun ⟨⟨a, c⟩, b, d⟩ => ⟨⟨a, b⟩, c, d⟩⟩

theorem VRange.empty_has (r : VRange) (v : Ver) (h : r.empty) : ¬ r.has v := by
  simp only [VRange.empty, VRange.has, Ver.lt, Ver.le] at *
  omega`);
    md(r`And the merge is a merge in lesson 5's sense: commutative, associative and idempotent. So the constraints can be merged in any order, as the resolver happens to find them while it walks through the dependencies, and seeing the same one twice changes nothing.`);
    lean(r`theorem Ver.max_comm (a b : Ver) : a.max b = b.max a := by
  unfold Ver.max
  by_cases h1 : a.le b <;> by_cases h2 : b.le a <;> simp only [h1, h2, ↓reduceIte] <;>
    (cases a; cases b; simp only [Ver.le] at h1 h2; simp only [Ver.mk.injEq]; omega)

theorem Ver.min_comm (a b : Ver) : a.min b = b.min a := by
  unfold Ver.min
  by_cases h1 : a.le b <;> by_cases h2 : b.le a <;> simp only [h1, h2, ↓reduceIte] <;>
    (cases a; cases b; simp only [Ver.le] at h1 h2; simp only [Ver.mk.injEq]; omega)

theorem Ver.max_assoc (a b c : Ver) : (a.max b).max c = a.max (b.max c) := by
  unfold Ver.max
  by_cases ab : a.le b <;> by_cases bc : b.le c <;> by_cases ac : a.le c <;> simp only [ab, bc, ac, ↓reduceIte] <;>
    (cases a; cases b; cases c; simp only [Ver.le] at ab bc ac; simp only [Ver.mk.injEq]; omega)

theorem Ver.min_assoc (a b c : Ver) : (a.min b).min c = a.min (b.min c) := by
  unfold Ver.min
  by_cases ab : a.le b <;> by_cases bc : b.le c <;> by_cases ac : a.le c <;> simp only [ab, bc, ac, ↓reduceIte] <;>
    (cases a; cases b; cases c; simp only [Ver.le] at ab bc ac; simp only [Ver.mk.injEq]; omega)

instance : Semilattice VRange where
  merge := VRange.merge
  merge_comm r s := by simp only [VRange.merge, Ver.max_comm, Ver.min_comm]
  merge_assoc r s t := by simp only [VRange.merge, Ver.max_assoc, Ver.min_assoc]
  merge_idem r := by cases r; simp [VRange.merge, Ver.max, Ver.min]`);
    sec("A resolver");
    md(r`A resolver merges every constraint on a library, then installs the newest published version left; since versions form a chain, "newest" always makes sense. Your project asks for ‹^1.2.0›, one dependency for ‹~1.4.2›, another for ‹>=1.3.0 <1.6.0›:`);
    lean(r`/-- The newest of the published versions a range allows, if any. -/
def newest (published : List Ver) (r : VRange) : Option Ver :=
  published.foldl (fun best v =>
    if r.has v then (match best with
      | some b => if b.le v then some v else best
      | none => some v)
    else best) none

/-- Merge every constraint, then take the newest version left. -/
def resolve (published : List Ver) : List VRange → Option Ver
  | [] => none
  | r :: rs => newest published (rs.foldl VRange.merge r)

def say : Option Ver → String
  | some v => s!"install {v}"
  | none => "conflict: no published version meets every constraint"

/-- The library's published versions. -/
def lib : List Ver := [⟨1, 2, 0⟩, ⟨1, 3, 5⟩, ⟨1, 4, 1⟩, ⟨1, 4, 3⟩, ⟨1, 4, 7⟩, ⟨1, 5, 0⟩, ⟨1, 6, 2⟩, ⟨2, 0, 0⟩, ⟨2, 1, 0⟩]

#eval say (resolve lib [caret ⟨1, 2, 0⟩, tilde ⟨1, 4, 2⟩, ⟨⟨1, 3, 0⟩, ⟨1, 6, 0⟩⟩])
#eval say (resolve lib [caret ⟨1, 2, 0⟩, tilde ⟨1, 4, 2⟩, caret ⟨2, 0, 0⟩])`);
    md(r`A third dependency that needs ‹^2.0.0› makes the merge empty. A real resolver does not stop there: it backtracks, and tries an older version of the dependency that imposed the constraint, which may ask for less; that search is where resolving gets hard (in general, as hard as satisfiability). npm sidesteps it by installing two copies of the library, one for each side.`);
    lx(r`theorem ab_conflict : ((caret ⟨1, 2, 0⟩).merge (caret ⟨2, 0, 0⟩)).empty := by`, r`Prove that ‹^1.2.0› and ‹^2.0.0› conflict.`, r`  decide`, [
      r`A statement about two concrete ranges: ‹decide› computes it.`,
    ]);
    lx(r`theorem merge_left (r s : VRange) (v : Ver) (h : (r.merge s).has v) : r.has v := by`, r`Prove that a version in a merged range meets the first constraint, for every range and version.`, r`  exact ((VRange.has_merge r s v).mp h).1`, [
      r`‹VRange.has_merge r s v› is an ‹↔›; its ‹.mp› turns ‹h› into a pair.`,
      r`The first half of the pair is ‹r.has v›.`,
    ]);
    md(r`The other way round, the smallest range that covers two ranges keeps the smaller lower end and the larger upper end. A lockfile updater uses it to describe "every version either side accepts" in one range, and it can be too generous: ‹~1.4.2› and ‹~1.6.0› are covered by $[1.4.2,\ 1.7.0)$, which also holds ‹1.5.0›, a version neither accepts. Ranges, like intervals, are not closed under union.`);
    lx(r`theorem hull_ok : (tilde ⟨1, 4, 2⟩).hull (tilde ⟨1, 6, 0⟩) = ⟨⟨1, 4, 2⟩, ⟨1, 7, 0⟩⟩ ∧
    (caret ⟨2, 0, 0⟩).hull (caret ⟨1, 3, 0⟩) = ⟨⟨1, 3, 0⟩, ⟨3, 0, 0⟩⟩ := by`, r`Define ‹VRange.hull›, the smallest range that covers both of two ranges. The proof is given: ‹decide› checks two examples.`, r`  decide`, [
      r`It is the merge with ‹max› and ‹min› swapped.`,
      r`‹def VRange.hull (r s : VRange) : VRange := ⟨r.lo.min s.lo, r.hi.max s.hi⟩›`,
    ], { start: "  decide", def: { start: "def VRange.hull (r s : VRange) : VRange := sorry", solution: "def VRange.hull (r s : VRange) : VRange := ⟨r.lo.min s.lo, r.hi.max s.hi⟩", forbid: [] } });
    sec("Exercises");
    md(r`Versions with two parts, in the engine. Answer ‹true› or ‹false›, or with a version as a pair.`);
    ex("le(lex(chain(3), chain(3)), (2, 0), (1, 2))", r`In the lexicographic order, is ‹2.0› at most ‹1.2›?`, [r`The major part decides.`]);
    ex("join(lex(chain(3), chain(3)), (1, 2), (2, 1))", r`The join of two versions in the lexicographic order is the newer one. What is the join of ‹1.2› and ‹2.1›?`, [r`In a chain the join of two elements is the larger.`]);
    ex("join(product(chain(3), chain(3)), (1, 2), (2, 1))", r`In the product order, what is the join of ‹1.2› and ‹2.1›? Is it either of them?`, [r`The least pair at least as large in each part.`], { hide: true });
    md(r`
> [!summary]
> Versions compare lexicographically, so they form a chain and any set of them has a newest. A constraint is an interval of that chain; constraints merge by intersecting, the merge is a semilattice, so the order the resolver meets them in does not matter, and an empty merge is a conflict that no choice of version can avoid. The smallest range covering two is the other operation, and it may cover versions neither side accepts.
`);
  });

  add("15-capstones.chalk", "Capstones: Sudoku and type inference", "A Sudoku solver and a type checker, both as propagator networks over lattices of partial information.", ({ sec, md, lean, lx }) => {
    sec("Capstones: Sudoku and type inference");
    md(r`
> [!goal]
> Solve a Sudoku and infer the types of a small program with the same machinery: cells of partial information, merges that are joins, and propagators run to a fixed point.
`);
    md(r`What we know of a Sudoku square is the set of digits still possible. It only shrinks as we learn, two facts about one square merge by intersecting, and an empty set is a contradiction: one more lattice of partial information, ordered by reverse inclusion. The machinery of the last three lessons applies unchanged, and so does a type checker's.`);
    sec("Sudoku");
    md(r`A square whose set is down to one digit removes that digit from its **peers**, the squares sharing its row, column or box. Here is a 4×4 grid; candidates are bits, so intersection is bitwise and.`);
    lean(r`/-- The candidates for one Sudoku square, as bits: bit d - 1 set when d is still possible. -/
structure Cands where
  mask : Nat
  deriving Repr, DecidableEq, Inhabited

instance : Semilattice Cands where
  merge a b := ⟨a.mask &&& b.mask⟩
  merge_comm a b := by rw [Nat.and_comm]
  merge_assoc a b c := by simp only [Nat.and_assoc]
  merge_idem a := by simp only [Nat.and_self]

def Cands.digits (c : Cands) : List Nat :=
  (List.range 4).filterMap fun i => if c.mask &&& (1 <<< i) != 0 then some (i + 1) else none

/-- The squares sharing a row, a column or a 2×2 box with square i of a 4×4 grid. -/
def peers (i : Nat) : List Nat :=
  (List.range 16).filter fun j => j != i && (j / 4 == i / 4 || j % 4 == i % 4 || (j / 8 == i / 8 && j % 4 / 2 == i % 4 / 2))

/-- One round: every square whose digit is known removes it from its peers. -/
def eliminate (g : Array Cands) : Array Cands :=
  (List.range 16).foldl (fun g i =>
    match (g[i]!).digits with
    | [d] => (peers i).foldl (fun g j => g.set! j (merge g[j]! ⟨15 - (1 <<< (d - 1))⟩)) g
    | _ => g) g

/-- Rounds until nothing changes (at most n). -/
def solve (g : Array Cands) : Nat → Array Cands
  | 0 => g
  | n + 1 => let g' := eliminate g; if g' = g then g else solve g' n

def puzzle : List Nat := [1, 0, 0, 0,  0, 0, 3, 0,  0, 4, 0, 0,  0, 0, 0, 2]
def grid (p : List Nat) : Array Cands := (p.map fun d => if d == 0 then (⟨15⟩ : Cands) else ⟨1 <<< (d - 1)⟩).toArray

def showGrid (g : Array Cands) : String :=
  String.intercalate "\n" ((List.range 4).map fun r => String.intercalate " " ((List.range 4).map fun c =>
    match (g[r * 4 + c]!).digits with | [d] => toString d | _ => "."))

#eval IO.println (showGrid (solve (grid puzzle) 20))`);
    md(r`Four clues, and elimination alone fills all sixteen squares: every square that comes down to one digit narrows its peers in turn.

> [!try]
> Change ‹puzzle›: remove a clue and see which squares stay undecided (shown as ‹.›). Elimination alone does not solve every Sudoku; the book adds a second propagator ("the only place a digit can go in a unit") and, for hard ones, search.
`);
    lx(r`theorem every_square_has_seven_peers : (List.range 16).all (fun i => (peers i).length == 7) = true := by`, r`Check that every square of a 4×4 grid has seven peers: three in its row, three in its column, and one more in its box.`, r`  decide`, [r`The statement is a finite computation: ‹decide› runs it.`]);
    sec("Type inference by propagation");
    md(r`A type checker can work the same way: a cell per expression holding what is known of its type, in the flat lattice (unknown, a type, or a conflict), and a propagator per typing rule. For ‹e := if c then x + 1 else y›: a condition is a boolean, ‹+› takes and gives integers, and both branches have the type of the result.`);
    lean(r`inductive Ty where
  | int | bool
  deriving Repr, DecidableEq

instance : ToString Ty := ⟨fun | .int => "int" | .bool => "bool"⟩

/-- a and b have the same type: whatever is known of one is known of the other. -/
def sameType (a b : Cell (Flat Ty)) : List Propagator :=
  [ do a.write (← b.read), do b.write (← a.read) ]

def inferExample : IO Unit := do
  let c ← Cell.new (Flat.unknown : Flat Ty)
  let x ← Cell.new (Flat.unknown : Flat Ty)
  let y ← Cell.new (Flat.unknown : Flat Ty)
  let e ← Cell.new (Flat.unknown : Flat Ty)
  let plus1 ← Cell.new (Flat.unknown : Flat Ty)
  let ps : List Propagator :=
    [ do c.write (.known .bool),          -- a condition is a bool
      do x.write (.known .int),           -- x + 1 adds ints
      do plus1.write (.known .int) ] ++   -- and gives an int
    sameType plus1 e ++ sameType y e      -- the branches have the result's type
  let rounds ← runToFixpoint ps
  IO.println s!"c : {← c.read}, x : {← x.read}, y : {← y.read}, e : {← e.read}  ({rounds} rounds)"

#eval inferExample`);
    md(r`The type of ‹y› was never written down: it flowed from ‹x + 1› through ‹e›. A program that used ‹y› as a boolean too would drive its cell to ‹conflict›: a type error, found by the same fixed point.`);
    md(r`
> [!summary]
> Sudoku and type inference are both "partial information, merged and propagated to a fixed point". The lattice makes the merges order-independent and the loop terminate; the propagators carry the problem's rules. That is the whole of the propagator model, from the first lesson's partial orders to a working solver.

The same merges, sent between machines instead of between cells, are the subject of the course *CRDTs: replicated data that converges*.
`);
  });
}, { leanPrelude: true });

// ---------------------------------------------------------------------------------------------------
// Course 6. The Lean is the book's own (From Propagators to Replicas, adekau/lean4learning), ported to
// Lean 4.37 in notebooks/sources/Crdt.lean and split here at its chapter headings; the book's
// compiled solutions become the lessons' Lean exercises.
const crdtLines = readFileSync(new URL("../../notebooks/sources/Crdt.lean", import.meta.url), "utf8").split("\n");
/** The line where the chapter block headed `name` starts (its `/- ====` line). */
const crdtAt = (name) => {
  const i = crdtLines.findIndex((l, k) => l.startsWith("/- ====") && (crdtLines[k + 1] ?? "").trimStart().startsWith(name));
  if (i < 0) throw new Error(`Crdt.lean: no chapter headed ${name}`);
  return i;
};
/** Lines `from`–`to` as Lean cells, one per top-level comment block (the book's own sections). */
function crdtCells(from, to) {
  const cells = [];
  let cur = [];
  for (const l of crdtLines.slice(from, to)) {
    if (l.startsWith("/- ") && cur.some((x) => x.trim())) { cells.push(cur.join("\n").trim()); cur = []; }
    cur.push(l);
  }
  if (cur.some((x) => x.trim())) cells.push(cur.join("\n").trim());
  return cells;
}
const crdtChapters = ["Crdt.GCounter", "Crdt.PNCounter", "Crdt.SList", "Crdt.LWW", "Crdt.ORSet", "Crdt.Perm", "Crdt.Delivery", "Crdt.VV", "Crdt.OpBased", "Crdt.Capstone", "Crdt.Limits", "Crdt.Solutions"];
/** Lesson `k`'s Lean (0-based): the first lesson starts at the top of the file. */
const crdtLesson = (k) => crdtCells(k === 0 ? 0 : crdtAt(crdtChapters[k - 1]), crdtAt(crdtChapters[k]));
const crdtAudit = crdtCells(crdtLines.findIndex((l, k) => l.startsWith("/- ====") && (crdtLines[k + 1] ?? "").includes("Axiom audit")), crdtLines.length);
const OPEN = "open Order.PartialOrder Order.BoundedJoinSemilattice in\n";

course("crdt", "CRDTs: replicated data that converges",
  "From Propagators to Replicas: counters, sets and registers that replicas update without coordinating and merge as joins, each design the fix for the last one's bug; the main theorem that they converge; gossip, version vectors, op-based CRDTs, a replicated store, and the limits.",
  "Distributed systems", (add, app) => {

  add("01-replicas.chalk", "Replicas and the merge discipline", "Two replicas lose an update; the three laws a merge needs so that the network cannot make it lose one: states in a semilattice, merge as join.", ({ sec, md, m, ex, lean }) => {
    sec("Replicas and the merge discipline");
    md(r`
> [!goal]
> Watch two replicas lose an update, find the three laws a merge must obey so that the network cannot make it lose one, and name what obeys them: a state-based CRDT.
`);
    md(r`A like counter runs on two phones, ‹a› and ‹b›. Each phone keeps its own copy of the count (a **replica**), so that a tap registers at once, even offline, and the phones sync when they can. Both start at 0, each user taps once, and then the phones sync. Both should read 2.`);
    md(r`
> [!try]
> The obvious design: each replica stores a number; a tap reads it, adds one and stores the result; a sync passes the latest number across. Predict what each phone reads after the sync.
`);
    sec("A lost update");
    md(r`‹replicas(…)› runs a design on named replicas through a schedule, one event per line: ‹a: …› is a local update at ‹a›, and ‹a -> b› has ‹b› merge ‹a›'s state. It answers with each replica's reading and draws a **space-time diagram**: a lane per replica, an arrow per message. Here the design is ‹lww›, "keep the latest write", and each tap writes what its phone read plus one, so both write 1. Step through it:`);
    m(`replicas(lww; a, b
  a: write 1
  b: write 1
  a -> b
  b -> a
)`, { step: 0 });
    md(r`The phones agree, and they are wrong: two taps, and both read 1. Each tap wrote "0 plus one"; the sync kept one write and dropped the other. No message was lost and nothing crashed, yet an update vanished. This is the **lost update**, and each design in this course is the fix for the previous design's version of it.`);
    sec("Overwrite does not even agree");
    md(r`‹lww› at least drops the same write everywhere: it compares timestamps (lesson 5). Plain overwrite, "keep the incoming value", does not. As a table, row $x$, column $y$ is what a replica holding $x$ keeps on hearing $y$:`);
    m("let Ow = op({a, b}; [a, b; a, b])");
    m("commutative(Ow)", { work: true });
    md(r`A replica that hears $a$ and then $b$ ends at $b$; one that hears $b$ and then $a$ ends at $a$. The same messages in a different order leave the two in different states, for good:`);
    m("fold(Ow; a, b)");
    m("fold(Ow; b, a)");
    sec("What a merge must not care about");
    md(r`
> [!try]
> A real network delays messages, so they arrive in any **order**; replicas pass on what they have heard, so updates arrive already **grouped** into other replicas' states; and it retries, so a message can arrive **twice**. For each, what must a merge $\sqcup$ satisfy so that it cannot change the outcome?
`);
    md(r`One law each:
- order: $x \sqcup y = y \sqcup x$ (**commutative**);
- grouping: $(x \sqcup y) \sqcup z = x \sqcup (y \sqcup z)$ (**associative**);
- duplicates: $x \sqcup x = x$ (**idempotent**).

An operation with all three is a **semilattice**, and a semilattice is the same thing as a join: setting $x \sqsubseteq y$ when $x \sqcup y = y$ gives a partial order in which $x \sqcup y$ is the least upper bound. Overwrite breaks the first law. "Keep the larger" keeps all three, so any order, grouping or repetition of the same messages gives the same result:`);
    m("let Mx = op({0, 1, 2}; [0, 1, 2; 1, 1, 2; 2, 2, 2])");
    m("semilattice(Mx)", { work: true });
    m("fold(Mx; 2, 0, 1, 1)");
    m("fold(Mx; 1, 1, 0, 2)");
    md(r`A merge that is a join only ever moves up. So an update must move up too: an update that moved a state down would be undone by the first merge with a replica that had not heard of it, whose state is still above. Lesson 3 meets this as a bug.`);
    md(r`
> [!definition] State-based CRDT
> A **state-based CRDT** keeps each replica's state in a join-semilattice with a least element $\bot$ (the state before anything has happened), makes every update **inflationary** (it goes up: $s \sqsubseteq u(s)$), and merges by the join. A replica then holds not a value but everything it has heard about the value, and hearing the same things in any order, grouping or number of times gives the same state.
`);
    md(r`This is the propagator cell from *Order and lattices* read again: there a cell gathered partial information from propagators on one scheduler; here a replica gathers it from other replicas over an unreliable network. The algebra is the same.`);
    sec("A preview of the fix");
    md(r`"Keep the larger" on the count itself does not save the like counter: after their taps both phones hold 1, and $\max(1, 1) = 1$. Adding the counts would remember both taps, but addition is not idempotent: a sync delivered twice counts its taps twice. Yet here is the same schedule on the counter the next lesson builds:`);
    m(`replicas(gcounter; a, b
  a: inc
  b: inc
  a -> b
  b -> a
)`);
    md(r`Two taps, and both read 2.`);
    sec("In Lean");
    md(r`The book's Lean, chapter by chapter, runs in this course's lessons; each lesson sees the ones before it. First the merge discipline as classes (with notation $\sqcup$ for the join, $\bot$ for the bottom, $\sqsubseteq$ for "knows at least as much"), the laws every join obeys (the ACI toolkit: associative, commutative, idempotent), the propagator machinery re-read as replicas, and chapter 1's naive counter, where an overwriting sync loses an update and ends at 2 when the truth is 3.`);
    for (const c of crdtLesson(0)) lean(c);
    sec("Exercises");
    ex("commutative(Mx)", r`Is "keep the larger" commutative?`, []);
    ex("idempotent(Ow)", r`Overwrite breaks commutativity. Does it keep idempotence, $x \sqcup x = x$ for every $x$? Answer ‹true› or ‹false›.`, [r`A replica holding $x$ hears $x$ again. What does overwrite keep?`]);
    ex("fold(Ow; b, a, b, a)", r`Under overwrite, a replica hears $b$, $a$, $b$, $a$ in that order. What does it hold?`, [r`The last one heard wins.`]);
    md(r`
> [!summary]
> A merge that chooses between values (overwrite, the latest write) loses updates, or leaves replicas disagreeing. A merge that is commutative, associative and idempotent, that is a join, makes the order, grouping and repetition of messages irrelevant; with updates that only go up, that is a state-based CRDT. It leaves a question for the next lesson: the count cannot be a single number, so what state would let "the larger of two states" keep every tap?
`);
  });

  add("02-gcounter.chalk", "The G-Counter", "Counting without coordination: why one number cannot be merged, and the fix, one slot per replica merged by pointwise maximum.", ({ sec, md, m, ex, lean, lx }) => {
    sec("The G-Counter");
    md(r`
> [!goal]
> Find a state for a counter whose join keeps every increment exactly once, and see why one slot per replica is forced.
`);
    md(r`Lesson 1 left the like counter broken. Both merges of a single number fail:
- **max** forgets: two phones that each counted one tap hold 1 and 1, and $\max(1, 1) = 1$;
- **sum** double-counts: it is not idempotent, so a state delivered twice adds its taps twice.

Max has the right laws; the state is too poor. Two 1s could be the same tap heard twice or two different taps, and max has to assume the first.`);
    md(r`
> [!try]
> What could the state record so that the larger of two states never mixes up two different taps? Think about who made each tap.
`);
    sec("One slot per replica");
    md(r`Record the taps **per replica**. Every replica keeps a slot for every replica and only ever increments its own. Then each slot has a single writer, so of two values for slot $a$ the larger one already counts every tap the smaller one does: max, slot by slot, is exactly right. The value is the sum of the slots. For two replicas a state is a pair, and the states form a product of chains:`);
    m("let C4 = chain(4)");
    m("let G = product(C4, C4)");
    m("join(G, (2, 0), (1, 3))", { work: true });
    md(r`Replica $a$ has counted 2 taps and heard of none of $b$'s; replica $b$ has heard of 1 of $a$'s and counted 3 of its own. Merged: $(2, 3)$, value 5, every tap once. Merging an older state such as $(1, 0)$, or the same state again, changes nothing:`);
    m("join(G, (2, 3), (1, 0))");
    md(r`
> [!definition] G-Counter
> A **G-Counter** (grow-only counter) on replicas $1, \dots, R$ is a vector of $R$ naturals, all zero at the start. Replica $i$ increments only entry $i$; merge is the entrywise maximum; the value is the sum of the entries.
`);
    md(r`
> [!mistake]
> Why only its own slot? Let any replica bump any slot. From $(1, 0)$, replicas $a$ and $b$ each count a tap in slot $a$, and both hold $(2, 0)$. Their merge:
`);
    m("join(G, (2, 0), (2, 0))");
    md(r`Three taps, value 2: the lost update is back, because slot $a$ now has two writers.`);
    sec("The lost update, fixed");
    md(r`Lesson 1's schedule, on a G-Counter. The work shows each state as a map from replicas to their slots:`);
    m(`replicas(gcounter; a, b
  a: inc
  b: inc
  a -> b
  b -> a
)`, { work: true });
    md(r`Merges need not be symmetric or complete. Step through three replicas: ‹a› sends to ‹b›, and ‹b› to ‹c›.`);
    m(`replicas(gcounter; a, b, c
  a: inc
  b: inc
  b: inc
  a -> b
  b -> c
)`, { step: 0 });
    md(r`
> [!try]
> ‹b› and ‹c› read 3, but ‹a› has heard from no one and reads 1. Which single message makes all three agree?
`);
    m(`replicas(gcounter; a, b, c
  a: inc
  b: inc
  b: inc
  a -> b
  b -> c
  c -> a
)`);
    sec("In Lean");
    md(r`The chapter opens with the two failed merges as theorems, ‹max_undercounts› and ‹add_overcounts›, and then builds the G-Counter as a function from replicas to naturals.`);
    for (const c of crdtLesson(1)) lean(c);
    md(r`The executable G-Counter renders as a list; rendering a merge is zipping the renders with $\max$. The lemma behind it:`);
    lx(`theorem zipWith_map_map {α β : Type} (f : β → β → β) (g h : α → β) :
    ∀ (l : List α), List.zipWith f (l.map g) (l.map h) = l.map (fun i => f (g i) (h i)) := by`,
      r`Prove that zipping two maps of a list is mapping the combined function.`, `  intro l
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.map_cons, List.zipWith_cons_cons]
    rw [ih]`, [r`Induction on the list.`, r`In the ‹cons› case, ‹simp only [List.map_cons, List.zipWith_cons_cons]› exposes the head, and the hypothesis handles the tail.`]);
    lean(`${OPEN}theorem toList_sup {R : Nat} (g h : GCounter R) :
    GCounter.toList (g ⊔ h)
      = List.zipWith Nat.max (GCounter.toList g) (GCounter.toList h) :=
  (zipWith_map_map Nat.max g h (List.finRange R)).symm

/-- A merge's value is at most the sum of the values... -/
theorem foldl_add_pair {ι : Type} (f g : ι → Nat) :
    ∀ (l : List ι) (a b : Nat),
      l.foldl (fun acc i => acc + (f i + g i)) (a + b)
        = l.foldl (fun acc i => acc + f i) a
            + l.foldl (fun acc i => acc + g i) b
  | [], _, _ => rfl
  | x :: t, a, b => by
      rw [List.foldl_cons, List.foldl_cons, List.foldl_cons,
          show a + b + (f x + g x) = (a + f x) + (b + g x) by omega]
      exact foldl_add_pair f g t (a + f x) (b + g x)

${OPEN}theorem value_sup_le {R : Nat} (g h : GCounter R) :
    GCounter.value (g ⊔ h) ≤ GCounter.value g + GCounter.value h := by
  have hle : ∀ i : Fin R, (g ⊔ h) i ≤ g i + h i := fun i =>
    Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  calc GCounter.value (g ⊔ h)
      ≤ (List.finRange R).foldl (fun acc i => acc + (g i + h i)) 0 :=
        GCounter.foldl_add_le hle _ (Nat.le_refl 0)
    _ = GCounter.value g + GCounter.value h := foldl_add_pair g h _ 0 0

/-- ... and strictly less as soon as the two have counted the same taps. -/
example :
    GCounter.value
        (GCounter.increment 0 (⊥ : GCounter 1) ⊔ GCounter.increment 0 ⊥)
      < GCounter.value (GCounter.increment 0 (⊥ : GCounter 1))
          + GCounter.value (GCounter.increment 0 (⊥ : GCounter 1)) := by
  decide`);
    sec("Exercises");
    ex("join(G, (3, 1), (2, 2))", r`Merge the G-Counter states $(3, 1)$ and $(2, 2)$. Write the pair as ‹(x, y)›.`, [r`Slot by slot, the maximum.`]);
    ex("join(G, (1, 3), (1, 2))", r`Replica $b$ holds $(1, 3)$. A delayed message arrives holding $(1, 2)$, an older state of $b$'s own. Merge it in.`, [r`Slot by slot, the maximum: an older state is below the current one.`]);
    md(r`
> [!summary]
> A single number cannot be merged: max cannot tell two taps from one tap heard twice, and sum counts repeats. One slot per replica, each with a single writer, makes max right: merge slot by slot, read the sum. Merging twice or merging stale states changes nothing, so the network may duplicate and reorder freely. But every update only adds: how do you count down when every update must go up?
`);
  });

  add("03-pncounter.chalk", "The PN-Counter", "Counting down without going down: the decrement a merge undoes, and the fix, two grow-only counters and a value that subtracts.", ({ sec, md, m, ex, lean }) => {
    sec("The PN-Counter");
    md(r`
> [!goal]
> Add decrements to the counter while every update still moves the state up.
`);
    md(r`The like button needs an unlike. The obvious decrement: a replica lowers its own slot.`);
    md(r`
> [!try]
> Replica $a$ has counted 2 taps, state $(2, 0)$, and $b$ has heard of them, so $b$ holds $(2, 0)$ too. Now $a$ decrements, to $(1, 0)$, and then $b$'s state arrives. Predict the merge.
`);
    m("let C4 = chain(4)");
    m("let G = product(C4, C4)");
    m("join(G, (1, 0), (2, 0))", { work: true });
    md(r`The decrement is undone. The join only goes up, the decrement went down, and $b$'s stale state, still above, wins: lesson 1's warning about updates that are not inflationary, now as a bug.`);
    sec("Count the decrements");
    md(r`The way out is the move every design in this course makes: if a merge loses information, put that information in the state. A decrement is not the removal of an increment but an event of its own, and events can be counted, in a G-Counter of their own. Keep two G-Counters, $P$ for increments and $N$ for decrements, and read the value as $P - N$. Every update raises one of them, so the state only goes up while the value may go down.`);
    md(r`
> [!definition] PN-Counter
> A **PN-Counter** is a pair of G-Counters $(P, N)$. Replica $i$ increments by raising its entry of $P$ and decrements by raising its entry of $N$; merge is the join of each half; the value is $\sum P - \sum N$.
`);
    md(r`For one replica a state is a pair $(p, n)$, ordered componentwise:`);
    m("let C3 = chain(3)");
    m("let PN = product(C3, C3)");
    m("le(PN, (1, 0), (1, 1))", { work: true });
    md(r`$(1, 0) \sqsubseteq (1, 1)$: a decrement moved the state up while the value went from 1 to 0.`);
    sec("The decrement survives");
    md(r`The schedule that undid the decrement, on a PN-Counter: $a$ counts two, $b$ hears of them, $a$ decrements, and $b$'s stale state reaches $a$. The state is a pair of G-Counters, increments and decrements:`);
    m(`replicas(pncounter; a, b
  a: inc
  a: inc
  a -> b
  a: dec
  b -> a
  a -> b
)`, { work: true });
    md(r`$b$'s state is no longer above $a$'s: $a$ has a decrement that $b$ lacks, and the merge keeps it. Both read 1.`);
    md(r`
> [!mistake]
> The value of a merge is not the larger value. An increment at $a$ (value 1) and a decrement at $b$ (value $-1$) merge to 0, not $\max(1, -1) = 1$:
`);
    m(`replicas(pncounter; a, b
  a: inc
  b: dec
  a -> b
  b -> a
)`);
    md(r`Only the state is merged; the value is read off it, and it is not monotone in the state.`);
    sec("In Lean");
    md(r`The chapter proves both halves of that: ‹decr_inflationary› (the state goes up) and ‹value_not_monotone› (the value need not), with ‹value_merge_ne_max› for the mistake above.`);
    for (const c of crdtLesson(2)) lean(c);
    md(r`A value that clamps at zero hides the negative truth: a seed for the last lesson.`);
    lean(`def clampedValue {R : Nat} (p : PNCounter R) : Nat :=
  (PNCounter.value p).toNat

example : clampedValue (PNCounter.decr 0 (⊥ : PNCounter 1)) = 0 := by decide
example : PNCounter.value (PNCounter.decr 0 (⊥ : PNCounter 1)) < 0 := by decide`);
    sec("Exercises");
    ex("le(PN, (2, 0), (1, 1))", r`For one replica, is the state $(2, 0)$ below $(1, 1)$? Answer ‹true› or ‹false›.`, [r`Compare componentwise.`]);
    ex("join(product(G, G), ((2, 0), (1, 0)), ((1, 1), (0, 1)))", r`Two replicas $a$, $b$; write a PN state as $(P, N)$, each half a pair of slots ($a$'s, $b$'s). Replica $a$ holds $((2, 0), (1, 0))$ and $b$ holds $((1, 1), (0, 1))$. Merge them. (The merged state reads $3 - 2 = 1$.)`, [r`$P$ and $N$ merge separately, each slot by the maximum.`]);
    md(r`
> [!summary]
> A decrement that lowers the state is undone by the next merge with a replica that has not heard of it. Counting decrements as events of their own keeps every update going up: the state is a pair of grow-only counters, and only the value, $P - N$, falls. Sets come next. Adding an element is easy; what is the decrement of a set?
`);
  });

  add("04-sets.chalk", "Sets that only grow", "G-Set and 2P-Set: union as the merge, the removal a merge brings back, tombstones, and the re-add they forbid.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Sets that only grow");
    md(r`
> [!goal]
> Replicate a set: adding merges by union for free; see why removing does not, and what it costs to make it work.
`);
    md(r`A shared shopping list. Adding is the easy half: replicas add items, and a merge takes the union. Union is a join (commutative, associative, idempotent), so a **G-Set** (grow-only set: states are sets, ordered by inclusion, merged by union) is a CRDT with no further thought:`);
    m("let S = subsets({x, y})");
    m("join(S, {x}, {y})");
    m("replicas(gset; a, b; a: add x; b: add y; a -> b; b -> a)");
    sec("Removal is the hard part");
    md(r`
> [!try]
> Both replicas hold $\{x\}$. Replica $a$ deletes $x$, leaving $\{\}$; then $b$'s state arrives. Predict the merge.
`);
    m("join(S, {}, {x})", { work: true });
    md(r`$x$ is back. Deleting moved the state down, and the join undid it: lesson 3's undone decrement, for sets. The fix is lesson 3's too: do not perform the removal, record it.`);
    sec("Tombstones: the 2P-Set");
    md(r`Keep a second grow-only set, the removed elements (**tombstones**). An element is in the set when it has been added and not removed. Both halves only grow, so a state is a pair in a product of semilattices:`);
    md(r`
> [!definition] 2P-Set
> A **2P-Set** (two-phase set) is a pair of G-Sets $(A, T)$, the added and the tombstoned elements. Adding $x$ puts it in $A$, removing it puts it in $T$, merge is union on each half, and the members are $A \setminus T$.
`);
    m("let TP = product(S, S)");
    m("join(TP, ({x}, {}), ({x}, {x}))", { work: true });
    m("join(TP, ({x}, {x}), ({x}, {}))");
    md(r`The removal survives the merge, in either order.`);
    sec("Removed for ever");
    md(r`
> [!try]
> $a$ adds $x$ and tells $b$; $b$ removes it; meanwhile $a$ adds $x$ again. After they exchange states, is $x$ in the set?
`);
    m(`replicas(twopset; a, b
  a: add x
  a -> b
  b: remove x
  a: add x
  b -> a
)`, { work: true });
    md(r`
> [!mistake]
> Both read $\{\}$: the re-add is lost, the lost update again. $a$'s second add puts $x$ in the added set, where it already is, so the merge cannot tell a re-add from the old add it has seen, and the tombstone outranks both. The next lessons tell adds apart, two ways: by time (last writer wins) and by a unique tag on each add (the OR-Set).
`);
    md(r`In the simulator a 2P-Set replica may remove only an element it has seen added, so a tombstone never comes before its add.`);
    sec("In Lean");
    md(r`To compute with finite sets (print them, decide equalities) the book represents them as **strictly sorted lists**: same members, same list, which is what antisymmetry needs. The chapter also proves the failed attempt wrong, ‹naiveRemove_resurrects›, and the 2P-Set's limit, ‹no_readd›.`);
    for (const c of crdtLesson(3)) lean(c);
    md(r`A sorted, duplicate-free sublist is no longer than the list it sits in; so a G-Set's size can only grow.`);
    lean(`${OPEN}theorem sorted_subset_length {α : Type} [TotalOrder α] :
    ∀ {l₁ l₂ : List α}, SList.Sorted l₁ → SList.Sorted l₂ →
      (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _, _ => Nat.zero_le _
  | a :: _, [], _, _, h => absurd (h a List.mem_cons_self) (by intro hx; cases hx)
  | a :: t₁, b :: t₂, h₁, h₂, h => by
      have hab : b ≼ a := SList.sorted_head_le h₂ a (h a List.mem_cons_self)
      by_cases he : a = b
      · subst he
        apply Nat.succ_le_succ
        apply sorted_subset_length (SList.sorted_tail h₁) (SList.sorted_tail h₂)
        intro x hx
        have hax : a ≺ x := SList.sorted_head_lt h₁ x hx
        cases List.mem_cons.mp (h x (List.mem_cons_of_mem a hx)) with
        | inl hxa => exact absurd (hxa ▸ hax) (TotalOrder.lt_irrefl a)
        | inr hm => exact hm
      · have hba : b ≺ a := ⟨hab, fun hc => he hc.symm⟩
        have hsub : ∀ x ∈ a :: t₁, x ∈ t₂ := by
          intro x hx
          have hbx : b ≺ x :=
            TotalOrder.lt_of_lt_of_le hba (SList.sorted_head_le h₁ x hx)
          cases List.mem_cons.mp (h x hx) with
          | inl hxb => exact absurd (hxb ▸ hbx) (TotalOrder.lt_irrefl b)
          | inr hm => exact hm
        have hlen := sorted_subset_length h₁ (SList.sorted_tail h₂) hsub
        simp only [List.length_cons] at *
        omega`);
    lx(`theorem size_monotone {s t : GSet} (h : s ⊑ t) :
    SList.size s ≤ SList.size t := by`, r`Prove that a G-Set's size never shrinks under the information order.`, `  exact sorted_subset_length s.sorted t.sorted h`, [r`‹sorted_subset_length› does the work; a G-Set carries the proof that its list is sorted (‹s.sorted›).`]);
    sec("Exercises");
    ex("le(TP, ({x}, {}), ({x}, {x}))", r`Is removing $x$ an inflation: is the 2P-Set state $(\{x\}, \{\})$ below $(\{x\}, \{x\})$? Answer ‹true› or ‹false›.`, [r`Compare the halves separately, by inclusion.`]);
    ex("join(TP, ({x, y}, {}), ({x}, {x}))", r`Merge the 2P-Set states $(\{x, y\}, \{\})$ and $(\{x\}, \{x\})$. Write it as ‹({…}, {…})›.`, [r`Union the added sets and the removed sets separately.`]);
    md(r`
> [!summary]
> Union is a join, so grow-only sets replicate for free. Deleting goes down and is undone by the next merge, so a removal must be recorded as a tombstone, which only grows too. The 2P-Set pays for that with "removed once, removed for ever": it cannot tell a re-add from an old add. Telling them apart needs more in the state, and the first idea is a clock.
`);
  });

  add("05-lww.chalk", "Last writer wins", "Overwrite, done lawfully: timestamps in the state, ties broken by replica, and what the merge silently throws away.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Last writer wins");
    md(r`
> [!goal]
> Make "the latest write wins" a lawful merge by putting time in the state, and see what it silently discards.
`);
    md(r`Some values should be overwritten: a display name, a thermostat's set point. Lesson 1's overwrite did not even converge, because "latest" meant "heard last", which differs from replica to replica. And the 2P-Set could not re-add because its merge could not tell which came later, the remove or the add. Both need the merge to know which write came later, so put that in the state: each write carries a **timestamp**, and the merge keeps the write with the larger one.`);
    md(r`
> [!try]
> Two replicas write different values with the same timestamp. Which should the merge keep?
`);
    md(r`The naive answer, "on a tie, keep the incoming one", is overwrite again on tied writes, and it is not commutative:`);
    m("let Naive = op({w1, w2}; [w1, w2; w1, w2])");
    m("commutative(Naive)", { work: true });
    md(r`Break ties with something every replica agrees on: the writer's identity. Compare writes by (timestamp, replica), lexicographically. That is a total order, and the maximum in a total order is a join. On three writes, ‹w3a› (stamp 3 at $a$), ‹w3b› (stamp 3 at $b$) and ‹w5a› (stamp 5 at $a$):`);
    m("let Lex = op({w3a, w3b, w5a}; [w3a, w3b, w5a; w3b, w3b, w5a; w5a, w5a, w5a])");
    m("semilattice(Lex)");
    md(r`
> [!definition] LWW-Register
> A **last-writer-wins register** holds a value with its stamp (timestamp, replica), or nothing ($\bot$, never written). A write at time $t$ by replica $i$ joins in the stamped write; merge keeps the write with the lexicographically larger stamp.
`);
    sec("A register, run");
    md(r`‹write v @ t› gives the timestamp; without one, it is the event's number. Here $b$ writes after $a$ in the schedule, but with a smaller stamp:`);
    m(`replicas(lww; a, b
  a: write red @ 5
  b: write blue @ 3
  a -> b
  b -> a
)`, { work: true });
    md(r`Red wins: "last" means the largest stamp, not the latest moment, and the clocks of different machines disagree. On a tie the replica decides, the same way at every replica (here ‹b›, listed after ‹a›):`);
    m(`replicas(lww; a, b
  a: write red @ 3
  b: write blue @ 3
  a -> b
  b -> a
)`);
    sec("What it throws away");
    md(r`
> [!mistake]
> Lesson 1's lost update was an LWW register: two taps each wrote "0 plus one", and the merge kept one. LWW converges by choosing, and the loser of two concurrent writes is discarded without a trace. For a display name that is the intended meaning; for a counter it loses taps.
`);
    m(`replicas(lww; a, b
  a: write 1
  b: write 1
  a -> b
  b -> a
)`);
    md(r`The **LWW-Element-Set** puts one LWW register per element, holding "added" or "removed". It fixes the 2P-Set's re-add (a later add outranks an earlier remove), but by the clock: a remove can cancel an add its replica never saw, if its stamp happens to be larger.`);
    sec("In Lean");
    for (const c of crdtLesson(4)) lean(c);
    md(r`The book's naive merge keeps the left write on a tie. Three tied writes: swapping the order of the first merge changes the answer.`);
    lean(`example :
    LWW.naiveMerge (LWW.naiveMerge (3, 1) (3, 2)) (3, 3)
      ≠ LWW.naiveMerge (LWW.naiveMerge (3, 2) (3, 1)) (3, 3) := by decide`);
    lx(`${OPEN}theorem lww_merge_bot {R : Nat} (x : LWW.LWWReg R Nat) : ⊥ ⊔ x = x := by`, r`Prove that the never-written register is the identity of merge.`, `  exact Order.sup_bot_left x`, [r`Every bounded join-semilattice has $\bot \sqcup x = x$: look in the merge discipline's toolkit for ‹sup_bot_left›.`]);
    sec("Exercises");
    ex("associative(Naive)", r`Is the naive tie merge associative? Answer ‹true› or ‹false›.`, [r`$(x \cdot y) \cdot z$ and $x \cdot (y \cdot z)$ both give $z$.`]);
    ex("fold(Lex; w3a, w3b, w3a)", r`With ties broken by replica, a replica holding ‹w3a› hears ‹w3b›, then its own ‹w3a› again. What does it hold?`, [r`Same timestamp: the replica breaks the tie, and $b$ comes after $a$.`]);
    md(r`
> [!summary]
> Timestamps in the state turn overwrite into a join, provided ties are broken the same way everywhere; otherwise merging stops being commutative. The register converges, but one of two concurrent writes is silently discarded: converging is not the same as keeping what users did. What a set needs is a remove that cancels exactly the adds it has seen, with no clock involved.
`);
  });

  add("06-orset.chalk", "The OR-Set: add wins", "Observed-remove: tag every add, and let a remove delete only the tags it has seen, so re-adds work and a concurrent add survives.", ({ sec, md, m, ex, lean, lx }) => {
    sec("The OR-Set: add wins");
    md(r`
> [!goal]
> Build a set where a remove cancels exactly the adds its replica has seen, so that re-adds work and an add racing a remove wins.
`);
    md(r`The 2P-Set's tombstone on $x$ kills every later add of $x$; the LWW-Element-Set lets a clock decide, so a remove can kill an add its replica never saw. Both remove too much.`);
    md(r`
> [!try]
> When replica $b$ removes $x$, which adds of $x$ should that remove cancel? What would the state need so that the merge can tell?
`);
    md(r`The adds $b$ has seen, and no others: not future ones, not concurrent ones it has not heard of. To cancel "the adds I have seen" the merge must tell adds apart, so give each add a **unique tag**: the replica and its own count of adds, a pair no replica mints twice. A remove tombstones the tags of $x$ it has seen. $x$ is in the set while some tag of it is not tombstoned. A re-add mints a fresh tag, which no old tombstone covers.`);
    md(r`
> [!definition] OR-Set
> An **observed-remove set** keeps a set of tagged adds and a set of tombstoned tags, both grow-only. Adding $x$ at replica $i$ records $x$ with a fresh tag of $i$'s; removing $x$ tombstones every tag of $x$ the replica holds; merge is union on each part; $x$ is a member when it has a tag that is not tombstoned.
`);
    sec("The 2P-Set's failure, rerun");
    md(r`The schedule that lost the 2P-Set's re-add, with one more message so that both replicas hear everything:`);
    m(`replicas(twopset; a, b
  a: add x
  a -> b
  b: remove x
  a: add x
  b -> a
  a -> b
)`);
    md(r`The same schedule on an OR-Set. Each add makes a tag of its own (‹x@a1› is ‹a›'s first add); ‹b›'s remove tombstones ‹x@a1›, the only tag it has seen, and ‹x@a2› survives:`);
    m(`replicas(orset; a, b
  a: add x
  a -> b
  b: remove x
  a: add x
  b -> a
  a -> b
)`, { work: true });
    md(r`
> [!theorem] Add wins
> Replica $i$ adds $e$ to its state $s_A$; concurrently, a peer removes $e$ from its state $s_B$, which has not seen that add ($s_B$'s count for $i$ is at most $s_A$'s). If both states are well formed, then $e$ is a member of the merge of the two results. Well formed means an invariant every reachable state keeps: tombstones cover only recorded adds, and a replica's count for each replica is above every tag of that replica's it has recorded.
`);
    md(r`
> [!mistake]
> Tags must never be reused. Let the re-add recycle the old tag ‹x@a1›: then $b$'s earlier remove, which tombstoned ‹x@a1›, also kills the re-add (‹tag_reuse_bites› in the Lean below).
`);
    sec("In Lean");
    for (const c of crdtLesson(5)) lean(c);
    md(r`Tombstones are the price: they only ever accumulate.`);
    lx(`theorem orset_tombs_size_monotone {R : Nat} {s t : ORSet R} (h : s ⊑ t) :
    SList.size s.tombs ≤ SList.size t.tombs := by`, r`Prove that an OR-Set's tombstones never shrink.`, `  exact sorted_subset_length s.tombs.sorted t.tombs.sorted h.2.1`, [r`The order on OR-Set states compares the tombstone sets as its second component: ‹h.2.1›.`, r`Lesson 4's ‹sorted_subset_length› finishes it.`]);
    sec("Exercises");
    md(r`An OR-Set state for one element $x$, as a pair (tags added, tags tombstoned) over two tags: ‹t1›, an add both replicas saw, and ‹t2›, a later re-add.`);
    m("let T = subsets({t1, t2})");
    m("let OR = product(T, T)");
    ex("join(OR, ({t1, t2}, {}), ({t1}, {t1}))", r`Replica $a$ holds $(\{t1, t2\}, \{\})$. Replica $b$ removed $x$ having seen only ‹t1›: it holds $(\{t1\}, \{t1\})$. Merge them. Write it as ‹({…}, {…})›.`, [r`Union each half.`, r`‹t2› is added and not tombstoned, so $x$ is still in the set: add wins.`]);
    md(r`
> [!summary]
> A unique tag on every add makes removal precise: a remove deletes what it observed and nothing else. Re-adds work, a concurrent add survives a remove, and the cost is tombstones that never go away. Every run so far has ended with the replicas agreeing; the next lesson proves they always will.
`);
  });

  add("07-convergence.chalk", "Multisets, folds and the main theorem", "Why the three laws are exactly enough: drop one and a network breaks it; keep all three and the same updates give the same state, proved once for every CRDT.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Multisets, folds and the main theorem");
    md(r`
> [!goal]
> Prove, once for every design in this course, that replicas which have received the same updates are in the same state, and see that each of the three laws is needed.
`);
    md(r`Every run so far ended with the replicas agreeing, but a run is one schedule. Lesson 1 matched each law of a join to something the network does: commutativity to reordering, associativity to relaying, idempotence to duplication.`);
    md(r`
> [!try]
> Drop one law at a time. Which network behaviour can then make two replicas with the same updates disagree?
`);
    sec("Drop a law, break a network");
    md(r`Drop commutativity: overwrite. Two replicas hear the same two messages in different orders and disagree:`);
    m("let Ow = op({a, b}; [a, b; a, b])");
    m("fold(Ow; a, b)");
    m("fold(Ow; b, a)");
    md(r`Drop associativity: "keep the winner" of rock, paper, scissors. It is commutative and idempotent, but grouping matters:`);
    m("let RPS = op({r, p, s}; [r, p, r; p, p, s; r, s, s])");
    m("commutative(RPS)");
    m("associative(RPS)", { work: true });
    md(r`A replica that merged $r$ and $p$ and then hears $s$ holds $s$; one that holds $r$ and hears from a relay that had already merged $p$ and $s$ holds $r$. Drop idempotence: addition is commutative and associative, and one duplicated delivery counts twice (‹comm_assoc_not_enough› in the Lean below).`);
    sec("Keep all three");
    md(r`
> [!theorem] Strong eventual consistency
> In any join-semilattice, folding the join from $\bot$ over two delivery lists with the same members, in any order and with any number of repetitions, gives the same state.
`);
    md(r`On a small table, the same updates in different orders and multiplicities:`);
    m("let Mx = op({0, 1, 2, 3}; [0, 1, 2, 3; 1, 1, 2, 3; 2, 2, 2, 3; 3, 3, 3, 3])");
    m("fold(Mx; 1, 3, 2)");
    m("fold(Mx; 2, 2, 1, 3, 1)");
    md(r`The proof does not shuffle lists. Each fold is the least upper bound of the members of its list, and the two lists have the same members, so the folds are the least upper bound of the same set, and a least upper bound is unique (antisymmetry). Along the way the book makes "a list, up to order" a type, a **quotient**: lists modulo permutation are multisets, and the fold is defined on them because a permutation does not change it.`);
    sec("In Lean");
    for (const c of crdtLesson(6)) lean(c);
    md(r`Multiset union is well defined on the quotient because appending respects permutation, on either side:`);
    lean(`theorem perm_append_right {α : Type} (m : List α) {l₁ l₂ : List α}
    (h : Perm l₁ l₂) : Perm (l₁ ++ m) (l₂ ++ m) := by
  induction h with
  | nil => exact Perm.refl m
  | cons x _ ih => exact .cons x ih
  | swap x y l => exact .swap x y (l ++ m)
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂`);
    lx(`theorem perm_append_left {α : Type} (m : List α) {l₁ l₂ : List α}
    (h : Perm l₁ l₂) : Perm (m ++ l₁) (m ++ l₂) := by`, r`Prove that prepending a list respects permutation.`, `  induction m with
  | nil => exact h
  | cons x t ih => exact .cons x ih`, [r`Induction on ‹m›, the list in front.`, r`‹Perm.cons x› extends a permutation by the same head.`]);
    lean(`def msetUnion {α : Type} : MSet α → MSet α → MSet α :=
  Quotient.lift₂ (fun l₁ l₂ => MSet.ofList (l₁ ++ l₂))
    (fun _ _ _ _ h₁ h₂ => Quotient.sound
      (.trans (perm_append_right _ h₁) (perm_append_left _ h₂)))

example : msetUnion (MSet.ofList [1, 2]) (MSet.ofList [3])
    = MSet.ofList [1, 2, 3] := rfl`);
    sec("Exercises");
    ex("fold(Mx; 3, 0, 3, 1)", r`Under "keep the larger", a replica receives $3, 0, 3, 1$. What is its state?`, []);
    ex("fold(RPS; s, p, r)", r`Under the rock-paper-scissors merge, a replica receives $s$, $p$, $r$ in that order. What does it hold? (Above, $r$, $p$, $s$ gave $s$.)`, [r`$s \cdot p = s$ first.`]);
    md(r`
> [!summary]
> Each law of a join answers one thing the network does, and without any one of them some network makes replicas disagree. With all three, the main theorem holds for every state-based CRDT at once: the same set of updates, in any order and any number of times, gives the same state. Its hypothesis is "the same updates". The next lesson asks what a network must do to deliver that.
`);
  });

  add("08-delivery.chalk", "Delivery: gossip, duplication and reordering", "What the network may do to messages, why only loss matters, eventual delivery as the one requirement, and a gossip driver that provably stops.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Delivery: gossip, duplication and reordering");
    md(r`
> [!goal]
> Find the one thing a state-based CRDT needs from the network, prove that it gives convergence, and write a gossip driver whose termination Lean accepts.
`);
    md(r`The main theorem assumed that the replicas had received the same updates. A real network delays messages, delivers them out of order, delivers them twice, and loses them. Which of these can a join absorb?`);
    sec("Delayed and duplicated messages");
    md(r`‹m := a› puts a copy of ‹a›'s state in flight; ‹b <- m› delivers it, possibly later, possibly twice.`);
    md(r`
> [!try]
> Below, ‹m› leaves ‹a› after its first increment and reaches ‹b› only after ‹b› has heard ‹a›'s newer state, and then again. Predict whether the old message changes ‹b›.
`);
    m(`replicas(gcounter; a, b, c
  a: inc
  m := a
  a: inc
  a -> b
  b <- m
  b <- m
  c <- m
  b -> c
)`, { step: 0 });
    md(r`It changes nothing: an old state is below the newer one, so joining it in is a no-op, and a duplicate is idempotence at work. ‹c› gets the stale message first and catches up through ‹b›.`);
    sec("Lost messages");
    md(r`A message that never arrives is different:`);
    m(`replicas(gcounter; a, b
  a: inc
  m := a
  a: inc
)`);
    md(r`No merge can recover an update that never reached a replica. So the one requirement is **eventual delivery**: every update reaches every replica in the end, directly or relayed inside some other replica's state, after any delays and duplicates.`);
    sec("The network, twice over");
    md(r`The Lean builds the network two ways. As a **trace semantics**: a step relation on configurations (an update, a send, or the delivery of any message in flight, which stays in flight, so it can be delivered again or never), and the theorem that once every update has reached every replica, all replicas hold equal states. And as an **executable gossip driver**, run until no exchange teaches anyone anything new; Lean accepts its recursion because a measure, the number of updates still missing somewhere, strictly decreases with each exchange.`);
    sec("In Lean");
    for (const c of crdtLesson(7)) lean(c);
    md(r`Replicas never forget: what a replica has seen only grows along any execution.`);
    lx(`${OPEN}theorem seen_monotone {R : Nat} {σ : Type} [BoundedJoinSemilattice σ]
    {c₁ c₂ : Delivery.Config R σ} (h : Delivery.Reachable c₁ c₂)
    (r : Fin R) : ∀ x ∈ c₁.seen r, x ∈ c₂.seen r := by`, r`Prove that a replica's seen updates only grow along any execution.`, `  induction h with
  | refl => intro _ hx; exact hx
  | tail _ hs ih =>
      intro x hx
      have hx₂ := ih x hx
      cases hs with
      | update r' v =>
          show x ∈ (if r = r' then v :: _ else _)
          by_cases hr : r = r'
          · subst hr; simp; exact Or.inr hx₂
          · simp [hr]; exact hx₂
      | send r' r'' => exact hx₂
      | deliver r' p hp =>
          show x ∈ (if r = r' then p.2 ++ _ else _)
          by_cases hr : r = r'
          · subst hr; simp; exact Or.inr hx₂
          · simp [hr]; exact hx₂`, [
      r`Induction on the reachability derivation: ‹refl› and ‹tail›.`,
      r`In the ‹tail› case, case on the last step: an update or a delivery may add to some replica's list (‹by_cases› on whether it is ‹r›); a send changes nothing.`,
    ]);
    sec("Exercises");
    m("let C3 = chain(3)");
    m("let G = product(C3, C3)");
    ex("le(G, (1, 0), (2, 1))", r`A G-Counter replica holds $(2, 1)$ when a delayed message holding $(1, 0)$ arrives. Is the message's state below the replica's, so that delivering it changes nothing? Answer ‹true› or ‹false›.`, [r`Compare slot by slot.`]);
    md(r`
> [!summary]
> Delay, reordering and duplication cost a join nothing; only loss matters, so eventual delivery is the whole requirement, and under it every state-based CRDT converges. The gossip driver runs that argument as a program, and its termination is a theorem. One question has waited since lesson 5: LWW threw away one of two concurrent writes. How could a replica even tell that two writes were concurrent?
`);
  });

  add("09-version-vectors.chalk", "Version vectors and causality", "Time without clocks: record how much you have seen from each replica, which is the G-Counter again, and read concurrency as incomparability.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Version vectors and causality");
    md(r`
> [!goal]
> Tell "newer" from "concurrent" without clocks, by recording how many events of each replica have been seen.
`);
    md(r`LWW compared timestamps, so of two writes it always called one later, even when neither writer had seen the other's write. To do better a replica must answer a different question: had the writer of this state seen my write, or did we write without knowing of each other?`);
    md(r`
> [!try]
> What could a state carry to answer that? Think of what a G-Counter's slots record.
`);
    md(r`For each replica, how many of its events I have seen. That is a G-Counter's state read differently: a slot per replica, merged by the maximum, all zeroes at the start.`);
    md(r`
> [!definition] Version vector
> A **version vector** has one entry per replica: how many of that replica's events have been seen. Event $e$ **happened before** $f$ when $e$'s vector is strictly below $f$'s; $e$ and $f$ are **concurrent** when neither vector is below the other.
`);
    m("let C3 = chain(3)");
    m("let V = product(C3, C3)");
    m("le(V, (1, 0), (0, 1))", { work: true });
    m("le(V, (0, 1), (1, 0))");
    m("join(V, (1, 0), (0, 1))");
    md(r`A first event at replica 1 and a first event at replica 2 are concurrent: neither saw the other. Concurrency is not a failure to know the order; it is a fact about what each replica had seen. Their join, $(1, 1)$, is a history that includes both.`);
    sec("Clocks on a diagram");
    md(r`‹clocks› computes the vector of every event in a space-time diagram: each process as its events in order, each arrow a message from its sending to its receipt. Here ‹a1› sends to ‹b2›, and ‹b1› to ‹a3›:`);
    m("clocks({a1, a2, a3}, {b1, b2}; a1->b2, b1->a3)");
    md(r`‹a1› at $(1, 0)$ is below ‹b2› at $(1, 2)$: through the message, ‹a1› happened before ‹b2›. ‹a2› at $(2, 0)$ and ‹b2› at $(1, 2)$ are incomparable: concurrent. The happens-before order itself:`);
    m("let E = events({a1, a2, a3}, {b1, b2}; a1->b2, b1->a3)");
    m("concurrent(E, a2, b2)");
    md(r`With version vectors a register can keep both of two concurrent writes instead of dropping one (a multi-value register; this course does not build it), and a network can deliver **causally**: hold a message until it is the next event of its sender and everything it depends on has been seen.`);
    sec("In Lean");
    for (const c of crdtLesson(8)) lean(c);
    lx(`${OPEN}theorem vv_merge_lub {R : Nat} {v w u : VV R} (hv : v ⊑ u) (hw : w ⊑ u) :
    v ⊔ w ⊑ u := by`, r`Prove that the merged version vector is below any vector above both: it is the least upper bound of the two histories.`, `  exact sup_le v w u hv hw`, [r`It is the join's defining property, ‹sup_le›.`]);
    sec("Exercises");
    ex("le(V, (1, 1), (2, 1))", r`Is the version vector $(1, 1)$ below $(2, 1)$, so that its event happened before the other? Answer ‹true› or ‹false›.`, []);
    ex("join(V, (2, 0), (0, 1))", r`Merge the version vectors $(2, 0)$ and $(0, 1)$.`, [r`Pointwise maximum.`]);
    ex("concurrent(E, a3, b2)", r`In the diagram above, are ‹a3› and ‹b2› concurrent? Answer ‹true› or ‹false›.`, [r`Compare their clocks, $(3, 1)$ and $(1, 2)$.`]);
    md(r`
> [!summary]
> Version vectors are G-Counters that count events: their order is causality, their join merges histories, and incomparable vectors are concurrent events. Every design so far ships whole states. A state with a slot per replica grows with the system; why not ship just the operation?
`);
  });

  add("10-op-based.chalk", "Op-based CRDTs", "Shipping operations instead of states: what the join used to absorb becomes the network's job, commuting operations and exactly-once delivery.", ({ sec, md, m, lean, lx }) => {
    sec("Op-based CRDTs");
    md(r`
> [!goal]
> Ship operations instead of states, and find out what the network must then promise.
`);
    md(r`A G-Counter's state has a slot per replica. With thousands of replicas, every sync ships thousands of numbers to say "one more tap". Why not ship the operation itself, "increment slot 3"?`);
    md(r`
> [!try]
> Lesson 8's network delays, reorders, duplicates and loses messages. Which of these can a message saying "increment slot 3" survive, applied on arrival?
`);
    md(r`Reordering, yes: increments commute. Duplication, no: an increment applied twice counts twice, and there is no join to absorb the repeat. A state-based counter shrugs off the same duplicate:`);
    m(`replicas(gcounter; a, b
  a: inc
  m := a
  b <- m
  b <- m
)`);
    md(r`
> [!definition] Op-based CRDT
> In an **operation-based** CRDT a replica ships each operation it performs, and every replica applies every operation once. Concurrent operations must **commute**, so that the order of arrival does not matter, and the transport must deliver each operation **exactly once**.
`);
    md(r`
> [!mistake]
> Sets are worse. Add and remove of the same element do not commute, so an op-based set also needs causal delivery; and a duplicated old remove, delivered after a re-add, kills the re-add. The Lean below proves both (‹setops_not_comm›, ‹op_set_dup_kills_readd›), and the counter's double count (‹op_dup_overcounts›).
`);
    md(r`The burden moves from the algebra to the network, in exchange for small messages. The two readings agree where they meet: for operations that only go up, joining the states a replica would ship after each operation gives exactly the state that replaying its operations gives (‹foldJoin_statesAlong›).`);
    sec("In Lean");
    for (const c of crdtLesson(9)) lean(c);
    md(r`Increments commute, so the G-Counter is also an op-based CRDT:`);
    lx(`theorem increment_comm {R : Nat} (i j : Fin R) (g : GCounter R) :
    GCounter.increment i (GCounter.increment j g)
      = GCounter.increment j (GCounter.increment i g) := by`, r`Prove that increments commute, at any two slots (even the same one).`, `  exact (OpBased.opCounter R).comm i j g`, [r`The op-based counter above already carries this fact as its ‹comm› field.`]);
    md(r`The op-based PN-Counter: an operation is a signed increment, and everything commutes.`);
    lean(`${OPEN}def opPNCounter (R : Nat) : OpBased.OpCRDT (Bool × Fin R) (PNCounter R) where
  init := ⊥
  apply o p :=
    if o.1 then (GCounter.increment o.2 p.1, p.2)
    else (p.1, GCounter.increment o.2 p.2)
  comm o₁ o₂ s := by
    by_cases h₁ : o₁.1 <;> by_cases h₂ : o₂.1 <;> simp [h₁, h₂]
    · rw [increment_comm]
    · rw [increment_comm]`);
    md(r`
> [!note] Collaborative text
> Text is where operations meet positions: an insert at 3 means something else once a concurrent insert has moved the text. [Collaborative text](#course=crdt&lesson=10&app=1), an optional notebook beside this lesson, compares Google Docs' answer, operational transformation, with a sequence CRDT whose operations commute.
`);
    md(r`
> [!summary]
> State-based CRDTs tolerate any network that eventually delivers; op-based CRDTs need commuting operations and exactly-once delivery, in exchange for small messages. For inflationary operations the Lean proves the two readings of a history agree. Every part is now built: can they be put together into one store without new proofs?
`);
  });

  app("10a-collaborative-text.chalk", "Collaborative text", "Two people typing into one document, as Google Docs lets them: operational transformation, which rewrites an edit's position past a concurrent one (TP1, the TP2 it needs without a server, and Jupiter's server that avoids it), against a sequence CRDT, the RGA, whose edits name a character instead and commute.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Collaborative text");
    md(r`
> [!goal]
> See why two people's edits to one text diverge when they are replayed by position; fix it twice: by transforming an edit past a concurrent one (operational transformation, as in Jupiter and Google Docs), and by naming characters instead of positions (a sequence CRDT, the RGA); and compare what each fix costs.
`);
    md(r`An application of lesson 10, outside the course's order: nothing later depends on it. It uses tombstones (lesson 4), causal delivery (lesson 9), and op-based CRDTs (lesson 10). The Lean is in a namespace of its own, ‹Collab›, and uses nothing from the course's library.`);
    sec("Two people, one document");
    md(r`Alice and Bob share the text "cat". Alice inserts an x at position 1, after the c; at the same time Bob deletes position 2, the t. Positions count from 0. Each applies their own edit at once and sends it to the other, who applies it on arrival, as lesson 10's operations are applied.`);
    lean(r`namespace Collab

/-- An edit at a position: insert a character (typed at a site), delete one, or nothing at all. -/
inductive Op where
  | ins (p : Nat) (c : Char) (site : Nat)
  | del (p : Nat)
  | nop
  deriving Repr, DecidableEq

/-- Apply an edit to a text, as a list of characters. -/
def Op.apply : Op → List Char → List Char
  | .ins p c _, s => s.take p ++ c :: s.drop p
  | .del p, s => s.take p ++ s.drop (p + 1)
  | .nop, s => s

/-- The same, on a ‹String›, to read the results. -/
def edit (o : Op) (t : String) : String := String.ofList (o.apply t.toList)

end Collab`);
    lean(r`#eval Collab.edit (.del 2) (Collab.edit (.ins 1 'x' 1) "cat")   -- Alice: her insert, then Bob's delete
#eval Collab.edit (.ins 1 'x' 1) (Collab.edit (.del 2) "cat")   -- Bob: his delete, then Alice's insert`);
    md(r`Alice reads "cxt" and Bob reads "cxa". Bob meant the t; in Alice's text, after her insert, position 2 is the a. A position names a character only in the text it was counted in, and the two texts have moved apart.`);
    md(r`
> [!try]
> The edits are fine; the positions are stale. Two ways out: rewrite a remote edit's position for what has happened locally since, or stop using positions at all. Which would you build?
`);
    sec("Operational transformation");
    md(r`
> [!definition] Transformation
> **Operational transformation** (OT) keeps positional edits and, before applying a concurrent remote edit $a$ after a local one $b$, rewrites it as $T(a, b)$: $a$ as it must read once $b$ has happened. An insert or delete before $a$'s position shifts it by one; a delete of the character $a$ deletes too makes $a$ do nothing; and two inserts at the same place need a **tie-break**, here the site number, so that both sites put the two characters in the same order.
`);
    lean(r`namespace Collab

/-- ‹T a b›: the edit ‹a›, rewritten to apply after a concurrent edit ‹b› has been applied. -/
def T : Op → Op → Op
  | .ins p c i, .ins q _ j => if q < p || (q == p && j < i) then .ins (p + 1) c i else .ins p c i
  | .ins p c i, .del q => if q < p then .ins (p - 1) c i else .ins p c i
  | .del p, .ins q _ _ => if q ≤ p then .del (p + 1) else .del p
  | .del p, .del q => if q < p then .del (p - 1) else if q == p then .nop else .del p
  | a, .nop => a
  | .nop, _ => .nop

end Collab`.replace(/‹|›/g, "`"));
    lean(r`#eval Collab.edit (Collab.T (.del 2) (.ins 1 'x' 1)) (Collab.edit (.ins 1 'x' 1) "cat")   -- Alice
#eval Collab.edit (Collab.T (.ins 1 'x' 1) (.del 2)) (Collab.edit (.del 2) "cat")   -- Bob`);
    md(r`Both read "cxa": Alice applied Bob's delete as ‹del 3›, past her x.`);
    md(r`
> [!definition] TP1
> A transformation is correct for two sites when, for any two concurrent edits $a$ and $b$, applying $a$ then $T(b, a)$ gives the same text as applying $b$ then $T(a, b)$. This is **TP1** (transformation property 1).
`);
    md(r`
> [!note] TP1 is a diamond
> From one text, $a$ and $b$ lead two ways, and $T(b, a)$ and $T(a, b)$ bring the two back to one text. That is the shape of local confluence in the systems course's [Rewriting systems](#course=systems&lesson=10): two rewrites of one term must join. There a critical pair joins when the rules already rewrite both results to a common term; here $T$ is written to supply the two edits that close the diamond.
`);
    lean(r`namespace Collab

/-- TP1 for two concurrent edits on a text: ‹a› then ‹b› rewritten, against ‹b› then ‹a› rewritten. -/
def tp1 (a b : Op) (s : List Char) : Bool := (T b a).apply (a.apply s) == (T a b).apply (b.apply s)

/-- Every edit a site can make on a text of length ‹n›: an insert at each of the ‹n + 1› places, a delete
at each of the ‹n› characters. -/
def edits (n site : Nat) (c : Char) : List Op :=
  (List.range (n + 1)).map (fun p => .ins p c site) ++ (List.range n).map .del

/-- TP1 for every pair of edits two sites can make on "abc". -/
theorem tp1_abc : (edits 3 1 'x').all (fun a => (edits 3 2 'y').all fun b => tp1 a b "abc".toList) = true := by
  decide

/-- ‹T› without the tie-break: of two inserts at one place, neither moves. -/
def Tnaive : Op → Op → Op
  | .ins p c i, .ins q _ _ => if q < p then .ins (p + 1) c i else .ins p c i
  | a, b => T a b

end Collab`.replace(/‹|›/g, "`"));
    md(r`That is a check, not a proof for every text: 49 pairs on one text of three letters. It covers every way two positions can compare (before, the same, after, at either end), which is all ‹T› looks at; the proof for every text is the same case split, with lemmas about ‹take› and ‹drop›.`);
    lx(r`example : (Collab.Tnaive (.ins 1 'y' 2) (.ins 1 'x' 1)).apply ((Collab.Op.ins 1 'x' 1).apply "abc".toList)
    ≠ (Collab.Tnaive (.ins 1 'x' 1) (.ins 1 'y' 2)).apply ((Collab.Op.ins 1 'y' 2).apply "abc".toList) := by`, r`‹Tnaive›, defined in the cell above, leaves out the tie-break: of two inserts at the same place, neither moves. Prove that it breaks TP1 when Alice (site 1) and Bob (site 2) both insert at position 1 of "abc".`, r`  decide`, [
      r`Both sides are computations on a fixed text: ‹decide› runs them and compares.`,
      r`Alice ends with "ayxbc", Bob with "axybc" (try ‹#eval› on each side).`,
    ]);
    md(r`
> [!mistake]
> Without a tie-break, two inserts at the same place each stay where they were, and the two sites put the characters in opposite orders. The site number is arbitrary, but it is the same at every site, and that is all a tie-break needs.
`);
    sec("Three sites, and Jupiter's server");
    md(r`With three sites, an edit can arrive after two concurrent ones, in either order, and is rewritten past different histories. TP1 is no longer enough: transforming $c$ past $a$ and then past $b$ rewritten, and past $b$ and then $a$ rewritten, must give the same edit. That is **TP2**. This ‹T› satisfies TP1 and fails TP2. On "ab", Alice inserts x at 1, Bob deletes position 0, and Carol inserts z at 0; a fourth site that receives them in two orders reads two texts:`);
    lean(r`namespace Collab

/-- Three concurrent edits applied in the order ‹a›, ‹b›, ‹c›, each rewritten past what came before it. -/
def inOrder (a b c : Op) (s : List Char) : List Char :=
  (T (T c a) (T b a)).apply ((T b a).apply (a.apply s))

end Collab

#eval String.ofList (Collab.inOrder (.ins 1 'x' 1) (.del 0) (.ins 0 'z' 3) "ab".toList)
#eval String.ofList (Collab.inOrder (.del 0) (.ins 1 'x' 1) (.ins 0 'z' 3) "ab".toList)

theorem Collab.not_tp2 : Collab.inOrder (.ins 1 'x' 1) (.del 0) (.ins 0 'z' 3) "ab".toList
    ≠ Collab.inOrder (.del 0) (.ins 1 'x' 1) (.ins 0 'z' 3) "ab".toList := by
  decide`.replace(/‹|›/g, "`"));
    md(r`"zxb" and "xzb". After Bob's delete, Alice's x and Carol's z both sit at position 0, a tie that was not a tie when they were typed, and the site numbers order them one way in one history and the other way in the other. Transformation functions that satisfy TP2 are hard to get right: dOPT, the algorithm of Ellis and Gibbs's GROVE editor (1989), diverges in cases like this one, and later work that checked published transformation functions with a theorem prover found TP2 counterexamples in several of them.`);
    md(r`
> [!definition] Jupiter: a server orders everything
> The Jupiter system (Nichols, Curtis, Dixon and Lamping, Xerox PARC, 1995) avoids TP2 altogether. Every client talks only to a central server, which puts all edits in one order; a client and the server are then two sites, and two sites need only TP1. A client applies its own edits at once, keeps those the server has not acknowledged, and transforms each edit from the server past them. Google Wave's operational transformation was built on Jupiter's design, and Google Docs also edits through a server with client–server operational transformation.
`);
    md(r`The price is the server: every edit goes through it, and two clients cut off from it cannot merge with each other. TP1 for two inserts is the exercise below, with the shift of an insert past a concurrent one as a function of its own:`);
    lean(r`namespace Collab

/-- TP1 for two concurrent inserts, x at ‹p› from site ‹i› and y at ‹q› from site ‹j›, each moved past the
other by ‹shift›: ‹shift p i q j› is where the insert at ‹p› goes once the one at ‹q› has happened. -/
def tp1Ins (shift : Nat → Nat → Nat → Nat → Nat) (p i q j : Nat) (s : List Char) : Bool :=
  (Op.ins (shift q j p i) 'y' j).apply ((Op.ins p 'x' i).apply s)
    == (Op.ins (shift p i q j) 'x' i).apply ((Op.ins q 'y' j).apply s)

end Collab`.replace(/‹|›/g, "`"));
    lx(r`theorem Collab.shiftIns_tp1 : ∀ p q : Fin 4,
    Collab.tp1Ins Collab.shiftIns p 1 q 2 "abc".toList = true ∧ Collab.tp1Ins Collab.shiftIns p 2 q 1 "abc".toList = true := by`, r`Write ‹shiftIns p i q j›: the new position of an insert at ‹p›, from site ‹i›, once a concurrent insert at ‹q›, from site ‹j›, has been applied. The statement is TP1 for every pair of inserts on "abc", from sites 1 and 2 in either role; the proof is given.`, r`  decide`, [
      r`An insert before yours pushes yours one place right; one after it does not.`,
      r`At the same place, one of the two must move, and both sites must agree which: compare the sites.`,
      r`‹def Collab.shiftIns (p i q j : Nat) : Nat := if q < p || (q == p && j < i) then p + 1 else p›`,
    ], { start: "  decide", def: { start: "def Collab.shiftIns (p i q j : Nat) : Nat := sorry", solution: "def Collab.shiftIns (p i q j : Nat) : Nat := if q < p || (q == p && j < i) then p + 1 else p", forbid: ["Collab.T", "Collab.Tnaive"] } });
    sec("Name the character, not the position");
    md(r`
> [!definition] A sequence CRDT: the RGA
> Give every character a unique **id**: a timestamp and the site that typed it, the timestamp a Lamport clock (one more than any the site has seen). An insert says which character it goes **after**, by id, not where. Two inserts after the same character go newest id first. A delete sets a **tombstone** on the character it names; the character stays, so inserts after it still have a place (lesson 4's tombstones). This is the **RGA**, the replicated growable array of Roh, Jeon, Kim and Lee (2011). Edits now name things that never move, and concurrent ones commute without being rewritten.
`);
    md(r`The course's ‹replicas› command runs it, as ‹rga›. Its updates are positional, as a cursor is: ‹ins x at 1› inserts after the character the replica sees at position 0, and ‹del 2› tombstones the one at 2. The work names each node by its character and id (‹x@4a›: x, timestamp 4, typed at ‹a›) and the node it follows:`);
    m(`replicas(rga; a, b
  a: ins c at 0
  a: ins a at 1
  a: ins t at 2
  a -> b
  a: ins x at 1
  b: del 2
  a -> b
  b -> a
)`, { work: true });
    md(r`Alice's x became the node x@4a, after c@1a; Bob's delete tombstoned t@3a. Neither depends on where the other's edit falls, and both read "cxa", with no transformation. The state is a set of nodes and a set of tombstones, merged by union, so the replicas converge by the course's main theorem; here it runs state-based, and an op-based RGA ships one node per insert, with causal delivery (lesson 9), since an insert after a node the receiver has not seen has nowhere to go yet.`);
    md(r`Two inserts after the same character, typed at once:`);
    m(`replicas(rga; a, b
  a: ins h at 0
  a: ins i at 1
  a -> b
  a: ins a at 2
  b: ins o at 2
  a -> b
  b -> a
)`, { work: true });
    md(r`Both follow i@2a, and both have timestamp 3: the tie goes to the replica listed first, ‹a›, at both replicas. The same in Lean, on a list of characters with their ids:`);
    lean(r`namespace Collab

/-- A character with its id, the timestamp and the site that typed it, and whether it is still there. -/
structure Atom where
  ts : Nat
  site : Nat
  c : Char
  live : Bool := true
  deriving Repr, DecidableEq

/-- ‹a› goes before ‹b›: the larger timestamp, then the larger site. -/
def Atom.newer (a b : Atom) : Bool := a.ts > b.ts || (a.ts == b.ts && a.site > b.site)

/-- Place ‹n› in the part of the text after its anchor: past every newer atom (a newer insert after the
same anchor, and everything inserted after that, which is newer still), before the first older one. -/
def skipIns (n : Atom) : List Atom → List Atom
  | [] => [n]
  | x :: xs => if x.newer n then x :: skipIns n xs else n :: x :: xs

/-- Insert ‹n› after the atom with id ‹(ts, site)›, found even if it is a tombstone. -/
def insAfter (ts site : Nat) (n : Atom) : List Atom → List Atom
  | [] => []
  | x :: xs => if x.ts == ts && x.site == site then x :: skipIns n xs else x :: insAfter ts site n xs

/-- Insert after an id; ‹ts = 0› is the start of the text. -/
def insert (ts site : Nat) (n : Atom) (doc : List Atom) : List Atom :=
  if ts == 0 then skipIns n doc else insAfter ts site n doc

/-- Delete by id: the atom stays, as a tombstone. -/
def delete (ts site : Nat) : List Atom → List Atom
  | [] => []
  | x :: xs => if x.ts == ts && x.site == site then { x with live := false } :: xs else x :: delete ts site xs

def text (doc : List Atom) : String := String.ofList ((doc.filter (·.live)).map (·.c))

def cat : List Atom := [⟨1, 1, 'c', true⟩, ⟨2, 1, 'a', true⟩, ⟨3, 1, 't', true⟩]

end Collab`.replace(/‹|›/g, "`"));
    lean(r`-- Alice's x after c (id 1 at site 1), and Bob's delete of t (id 3 at site 1), in both orders
#eval Collab.text (Collab.delete 3 1 (Collab.insert 1 1 ⟨4, 1, 'x', true⟩ Collab.cat))
#eval Collab.text (Collab.insert 1 1 ⟨4, 1, 'x', true⟩ (Collab.delete 3 1 Collab.cat))

theorem Collab.ins_del_comm : Collab.delete 3 1 (Collab.insert 1 1 ⟨4, 1, 'x', true⟩ Collab.cat)
    = Collab.insert 1 1 ⟨4, 1, 'x', true⟩ (Collab.delete 3 1 Collab.cat) := by
  decide`);
    lx(r`theorem Collab.ins_ins_comm :
    Collab.insert 1 1 ⟨4, 2, 'y', true⟩ (Collab.insert 1 1 ⟨4, 1, 'x', true⟩ Collab.cat)
      = Collab.insert 1 1 ⟨4, 1, 'x', true⟩ (Collab.insert 1 1 ⟨4, 2, 'y', true⟩ Collab.cat) := by`, r`Alice (site 1) inserts x and Bob (site 2) inserts y after the c, concurrently, both with timestamp 4. Prove that the two inserts commute: the text is the same whichever arrives first.`, r`  decide`, [
      r`Both sides are lists computed from ‹cat›: ‹decide› compares them.`,
      r`Bob's y has the larger site, so it is the newer id and goes first: both sides are c, y, x, a, t.`,
    ]);
    sec("What each costs");
    md(r`
- **Operational transformation** keeps edits small (a position and a character) and the text plain. The agreement lives in ‹T›: one rule per pair of edit kinds, TP1 always, and TP2 without a server. Jupiter's server makes TP1 enough, at the price of the server and of the client's queue of edits awaiting acknowledgement.
- **A sequence CRDT** needs no server and no transformation: any two replicas that have seen the same edits read the same text, the course's main theorem. The agreement lives in the ids. The costs: an id on every character, tombstones that stay (removing one safely needs every replica to have seen the delete, which is coordination again, lesson 12), and the ordering of concurrent runs of text. When two people type whole words at one place at once, a sequence CRDT can interleave them character by character; RGA keeps each person's forward-typed run together, and Kleppmann and others (2019) studied when such interleaving happens and how to avoid it.
`);
    md(r`Yjs and Automerge, libraries behind many collaborative editors, are sequence CRDTs of this family, which compress the ids of characters typed in a run.`);
    sec("Exercises");
    ex(`replicas(rga; a, b
  a: ins o at 0
  a: ins k at 1
  a -> b
  b: del 1
  a: ins s at 2
  a -> b
  b -> a
)`, r`Alice types "ok" and shares it; then Bob deletes the k while Alice adds an s after it. What does each replica read? Answer as the cell would, ‹{a↦…, b↦…}›.`, [
      r`Bob's delete tombstones the k; the node stays.`,
      r`Alice's s goes after the k, by id, so it survives the delete: the text is o, then s.`,
    ], { hide: true });
    ex(`replicas(rga; a, b
  a: ins a at 0
  b: ins x at 0
  a: ins b at 1
  b: ins y at 1
  a -> b
  b -> a
)`, r`Alice types "ab" and Bob types "xy", both into an empty document, at once. What does each read: interleaved, or each run whole?`, [
      r`a@1a and x@1b both follow the start, with the same timestamp: the replica listed first goes first.`,
      r`b@2a follows a@1a and y@2b follows x@1b: each run stays whole.`,
    ], { hide: true });
    md(r`
> [!note] See also
> [Collaborative editing with a server](#course=collab), a course of its own, builds Jupiter's server out in full: the client's queues and the server's versions, rebasing a sequence of edits as a grid of TP1 squares, optimistic concurrency on a versioned log, and this transform proved TP1 for every text.
`);
    md(r`
> [!summary]
> Replaying an edit by position breaks as soon as a concurrent edit moves the text under it. Operational transformation rewrites the edit's position past the concurrent ones: TP1 makes two sites agree, TP2 is what three need, and Jupiter's server, which orders everything, makes TP1 enough; Google Docs edits this way, through a server. A sequence CRDT such as the RGA names characters by unique ids instead, so edits commute and the replicas converge without a server, at the cost of an id per character and tombstones. One moves the agreement into the transformation and a server, the other into the ids.
`);
  });

  add("11-capstone.chalk", "Capstone: a replicated store", "A collaborative shopping list from the course's parts: an OR-Set of items, each with a PN-Counter quantity, converging with no new proofs.", ({ sec, md, m, lean }) => {
    sec("Capstone: a replicated store");
    md(r`
> [!goal]
> Assemble a collaborative shopping list from the earlier designs, run it under a scrambled schedule, and see that its convergence needs no new proof.
`);
    md(r`Alice, Bob and Carol share a shopping list. Items come and go, and an item can be crossed off and put back; each item has a quantity that goes up and down.`);
    md(r`
> [!try]
> Which design from this course would you use for the items, and which for a quantity? Why not the others?
`);
    md(r`Items: an **OR-Set**. A G-Set cannot remove, a 2P-Set cannot re-add, and an LWW-Element-Set lets a clock cancel an add the remover never saw. Quantities: a **PN-Counter** per item. An LWW register would drop one of two concurrent changes, and a G-Counter cannot go down.`);
    sec("The list, run");
    md(r`Alice and Carol both add bread; Bob adds eggs, thinks better of it, and adds milk; then Alice crosses bread off, having seen only her own add. The messages arrive in no particular order, one of them twice:`);
    m(`replicas(orset; alice, bob, carol
  alice: add bread
  carol: add bread
  bob: add eggs
  bob: remove eggs
  bob: add milk
  alice: remove bread
  bob -> alice
  carol -> alice
  bob -> alice
  alice -> bob
  alice -> carol
)`, { work: true });
    md(r`Bread stays: Alice's remove tombstoned only her own tag, and Carol's concurrent add wins. Eggs are gone, milk is there, and all three agree. Bread's quantity, a PN-Counter, with Alice adding two and Carol one:`);
    m(`replicas(pncounter; alice, bob, carol
  alice: inc
  alice: inc
  carol: inc
  alice -> bob
  carol -> bob
  bob -> alice
  bob -> carol
)`);
    sec("Why no new proof");
    md(r`The store is a pair, an OR-Set and a map from items to PN-Counters. A product of semilattices is a semilattice (join each part), and so is a map into one (join pointwise). So the store is a state-based CRDT as it stands, and lesson 7's theorem applies to it unchanged: in the Lean, ‹sec_store› is one line. The Lean runs the whole store (items and quantities) under three schedules, orderly, reversed with duplicates, and chaotic with self-merges, and prints the same list for every replica: bread ×3, milk ×1, no eggs.`);
    sec("In Lean");
    for (const c of crdtLesson(10)) lean(c);
    md(r`
> [!summary]
> Composition is the payoff: a store built from verified parts, with lattice products and pointwise maps, inherits strong eventual consistency without a single new proof. Every replica agrees on the list. Is what they agree on always right?
`);
  });

  add("12-limits.chalk", "What CRDTs cannot do", "Agreement is not correctness: a balance that converges below zero, invariants that need coordination, and the axiom audit.", ({ sec, md, m, lean }) => {
    sec("What CRDTs cannot do");
    md(r`
> [!goal]
> Find the boundary of the promise: replicas that converge agree, but what they agree on can still be wrong, and some invariants cannot be kept without coordination.
`);
    md(r`A bank balance as a PN-Counter, with one rule: it must never go below zero. The balance is 1, and both replicas know it. Each receives a withdrawal of 1 and approves it, because locally the balance is 1.`);
    md(r`
> [!try]
> Predict the balance once the replicas have synced.
`);
    m(`replicas(pncounter; a, b
  a: inc
  a -> b
  a: dec
  b: dec
  a -> b
  b -> a
)`, { work: true });
    md(r`Both read $-1$. They have converged, and the rule is broken. No cleverer merge fixes it: in the Lean, ‹no_bank_merge› shows that no idempotent merge can honour both of two withdrawals of 80 from 100. Idempotence forces the merge of $20$ with $20$ to be $20$, while honouring both withdrawals needs $-60$. Each replica was right about its own state and neither could know about the other's withdrawal without asking it first.`);
    md(r`The same boundary showed up earlier. LWW converges by discarding one of two concurrent writes. Tombstones pile up for ever, and throwing one away safely needs to know that every replica has seen its remove: agreement about the state of everyone, which is coordination again.`);
    md(r`Invariants that span replicas (no overdraft, unique usernames, at most ten seats sold) need coordination somewhere: a lock, consensus, or an escrow that hands each replica a share it may spend alone. CRDTs are for the state that does not need it.`);
    md(r`
> [!note] Where the coordination goes, in a real system
> [Scheduling without a lock](#course=crdt&lesson=12&app=1), an optional notebook beside this lesson, follows that sentence through a cluster scheduler: which of its questions are monotone and need no coordination (the CALM theorem), how Google's Omega puts the rest into one atomic step, and how an escrow of quotas removes even that.
`);
    sec("In Lean");
    for (const c of crdtLesson(11)) lean(c);
    md(r`
> [!note] The axiom audit
> The book closes by printing the axioms every headline theorem depends on. The main theorem needs only propositional extensionality; most of the others add quotient soundness at most. The few that list ‹Classical.choice› get it from Lean's own library: their proofs use ‹omega› or a core lemma about ‹≤› on ‹Nat›, which rest on it since Lean 4.37.
`);
    for (const c of crdtAudit) lean(c);
    md(r`
> [!summary]
> CRDTs buy availability and convergence without coordination, and they cannot buy invariants that relate replicas. Knowing which state needs which is the design decision this course leaves you with.
`);
  });
  app("12a-scheduling.chalk", "Scheduling without a lock", "Many schedulers, one cluster: what can be decided without asking anyone (CALM), Omega's optimistic transactions and their one atomic step, and an escrow of quotas that keeps a machine from being overcommitted with no coordination at all.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Scheduling without a lock");
    md(r`
> [!goal]
> Take a cluster scheduler apart into what grows and what is tested for absence; see why only the second needs coordination; follow Omega's answer, which keeps the coordination to one atomic step; and remove even that for capacity, with an escrow of quotas.
`);
    md(r`An application of lesson 12, outside the course's order: nothing later depends on it. It uses the PN-Counter (lesson 3), the main theorem (lesson 7), and the transition systems of *Transition systems, invariants and temporal logic* (its lessons 1–4: ‹system›, ‹invariant›, ‹reach›), each explained again where it is used.`);
    sec("Many schedulers, one cluster");
    md(r`A cluster is thousands of machines, each with so much CPU and memory, and a stream of tasks to place on them: long-running services, which want careful placement, and short batch jobs, which want to start now. One scheduler for everything is simple, and it is a queue every task waits in. Google's paper on Omega (Schwarzkopf, Konwinski, Abd-El-Malek and Wilkes, *Omega: flexible, scalable schedulers for large compute clusters*, EuroSys 2013) sorts the ways out into three designs:

- **Monolithic**: one scheduler places every task, Google's Borg among them. One view of the cluster and no conflicts, but every kind of task goes through the same code, one decision at a time.
- **Two-level**: a resource manager *offers* resources to several schedulers in turn, as Mesos does. An offered resource is locked away from the others while the offer is out: pessimistic, and a scheduler sees only what it is offered.
- **Shared state**, Omega's: every scheduler has a full copy of the cluster's state, decides on its own copy, and commits its claims to the shared state as a **transaction**, optimistically. Two schedulers can claim the same resources; then one commit fails, and that scheduler tries again.

The third gives every scheduler the whole view and no locks while it thinks. What it gives up, and what has to stay coordinated, is what this course can say precisely.`);
    sec("What can be decided without asking");
    md(r`
> [!theorem] CALM (Consistency As Logical Monotonicity)
> A program has a consistent implementation that needs no coordination exactly when it is **monotone**: when learning more facts can only add to its output, never take something back. (Hellerstein's conjecture; proved by Ameloot, Neven and Van den Bussche; see Hellerstein and Alvaro, *Keeping CALM*, 2020.)
`);
    md(r`This is the course's main theorem seen from the other side. A CRDT's state only grows, and a reading that is monotone in it, like a G-Counter's value, can be read anywhere, any time: later it can only be larger. A reading that is not monotone, like lesson 3's PN-Counter value or lesson 12's "is the balance at least 1?", can be overturned by a merge.

Sort a scheduler's questions that way:

- **The tasks submitted, the machines, the claims made**: each a set that only grows. Merging two schedulers' knowledge is union, and "has task 7 been placed?" asks whether a claim is *there*. Once true, it stays true.
- **"Does machine 4 have room for this task?"** asks whether enough claims are *not* there. One more claim, learned later, can turn yes into no. It is not monotone, so by CALM no coordination-free implementation answers it consistently.`);
    md(r`Two schedulers, ‹a› and ‹b›, and one machine with room for one more task. Each looks at its copy of the machine's PN-Counter of units in use, sees 0, places its task, and counts it:`);
    m(`replicas(pncounter; a, b
  a: inc
  b: inc
  a -> b
  b -> a
)`, { work: true });
    md(r`Both copies converge, to 2, on a machine with room for 1: overcommitted. It is lesson 12's overdraft in other words. Each scheduler's decision was right on what it knew; the question it answered, "is there room?", was about what it did *not* know.`);
    sec("Omega: one atomic step");
    md(r`Omega does not try to make "is there room?" monotone. It confines it. A scheduler plans on its copy, with no lock, as long as it likes; then it commits, and the commit is checked against the shared state *at that instant*: are the machines it claims still as it saw them? That check and the write are one atomic step, a compare-and-set, and it is the only coordination in the design.

As a transition system (the systems course's notation: variables, an initial state, and actions, each a guard and its updates, taken one at a time), two schedulers placing one task each on a machine with room for one. Without the check, planning and committing are two steps with a gap between them:`);
    m(`let Naive = system(
  var used in 0..2
  var a in {idle, planned, placed}
  var b in {idle, planned, placed}
  init used = 0 ∧ a = idle ∧ b = idle
  action aplan when a = idle ∧ used < 1 do a := planned
  action acommit when a = planned do used := used + 1, a := placed
  action bplan when b = idle ∧ used < 1 do b := planned
  action bcommit when b = planned do used := used + 1, b := placed
)`);
    m("invariant(Naive, used ≤ 1)", { step: 0 });
    md(r`The shortest run that breaks it: both plan while the machine is empty, then both commit. It is the lost update of the systems course's lesson 1, and the check-then-act of its lesson 3.

Omega's fix gives the machine a **sequence number**, raised by every commit to it. A scheduler records the number when it plans (‹sa›, ‹sb›); its commit succeeds only if the number is still the same, and otherwise the scheduler drops its plan and plans again:`);
    m(`let Cas = system(
  var used in 0..2
  var seq in 0..2
  var sa in 0..2
  var sb in 0..2
  var a in {idle, planned, placed}
  var b in {idle, planned, placed}
  init used = 0 ∧ seq = 0 ∧ sa = 0 ∧ sb = 0 ∧ a = idle ∧ b = idle
  action aplan when a = idle ∧ used < 1 do sa := seq, a := planned
  action acommit when a = planned ∧ seq = sa do used := used + 1, seq := seq + 1, a := placed
  action aabort when a = planned ∧ seq ≠ sa do a := idle
  action bplan when b = idle ∧ used < 1 do sb := seq, b := planned
  action bcommit when b = planned ∧ seq = sb do used := used + 1, seq := seq + 1, b := placed
  action babort when b = planned ∧ seq ≠ sb do b := idle
)`);
    m("invariant(Cas, used ≤ 1)");
    md(r`The run that broke ‹Naive› now ends differently: ‹a› commits first, the number moves on, and ‹b›'s commit finds it changed and aborts.`);
    m("trace(Cas; aplan, bplan, acommit, babort)", { step: 0 });
    md(r`
> [!note] A sequence number is a per-key lock, held for one instant
> The systems course's lesson 4 kept one lock per key and held it across the work. Omega keeps one number per machine and "holds" it only for the commit's instant: the scheduler thinks without a lock, and pays for a conflict with a retry instead of a wait. Kubernetes objects carry a ‹resourceVersion› that is used the same way.
`);
    sec("How much to compare");
    md(r`A commit checks the machines it claims. It could instead check the whole cell: one sequence number for everything, raised by every commit. That is simpler, and it aborts commits that did not conflict at all. Two machines with room for one task each; ‹a› places on the first and ‹b› on the second:`);
    m(`let Coarse = system(
  var u1 in 0..1
  var u2 in 0..1
  var seq in 0..2
  var sa in 0..2
  var sb in 0..2
  var a in {idle, planned, retry, placed}
  var b in {idle, planned, retry, placed}
  init u1 = 0 ∧ u2 = 0 ∧ seq = 0 ∧ sa = 0 ∧ sb = 0 ∧ a = idle ∧ b = idle
  action aplan when a = idle ∧ u1 = 0 do sa := seq, a := planned
  action acommit when a = planned ∧ seq = sa do u1 := 1, seq := seq + 1, a := placed
  action aabort when a = planned ∧ seq ≠ sa do a := retry
  action aretry when a = retry do a := idle
  action bplan when b = idle ∧ u2 = 0 do sb := seq, b := planned
  action bcommit when b = planned ∧ seq = sb do u2 := 1, seq := seq + 1, b := placed
  action babort when b = planned ∧ seq ≠ sb do b := retry
  action bretry when b = retry do b := idle
)`);
    m("reach(Coarse, b = retry)", { step: 0 });
    md(r`‹b› retried though nothing it claimed had changed. With a number per machine (‹Fine›, the same system with ‹seq1› and ‹seq2›), the two commits never meet:`);
    m(`let Fine = system(
  var u1 in 0..1
  var u2 in 0..1
  var seq1 in 0..1
  var seq2 in 0..1
  var sa in 0..1
  var sb in 0..1
  var a in {idle, planned, retry, placed}
  var b in {idle, planned, retry, placed}
  init u1 = 0 ∧ u2 = 0 ∧ seq1 = 0 ∧ seq2 = 0 ∧ sa = 0 ∧ sb = 0 ∧ a = idle ∧ b = idle
  action aplan when a = idle ∧ u1 = 0 do sa := seq1, a := planned
  action acommit when a = planned ∧ seq1 = sa do u1 := 1, seq1 := seq1 + 1, a := placed
  action aabort when a = planned ∧ seq1 ≠ sa do a := retry
  action aretry when a = retry do a := idle
  action bplan when b = idle ∧ u2 = 0 do sb := seq2, b := planned
  action bcommit when b = planned ∧ seq2 = sb do u2 := 1, seq2 := seq2 + 1, b := placed
  action babort when b = planned ∧ seq2 ≠ sb do b := retry
  action bretry when b = retry do b := idle
)`);
    m("reach(Fine, a = retry ∨ b = retry)");
    md(r`The Omega paper makes this a design choice and measures it: **fine-grained** conflict detection (per machine) against **coarse-grained** (any change since the plan). Coarse is cheaper to check and wastes work in retries; fine retries only on real conflicts. Both keep the invariant: the difference is how much a scheduler's work is thrown away, not whether the machine is overcommitted.`);
    sec("All or nothing");
    md(r`Some jobs are only useful whole: a job of two tasks that must run together (a **gang**). A transaction can be **incremental**, committing the claims that succeed and keeping them, or **all-or-nothing**, committing every claim or none. Two such jobs, ‹A› and ‹B›, each needing both of two machines; incrementally, each takes one machine and then waits for the other:`);
    m(`let Incremental = system(
  var m1 in {free, A, B}
  var m2 in {free, A, B}
  var a in {idle, half, running}
  var b in {idle, half, running}
  init m1 = free ∧ m2 = free ∧ a = idle ∧ b = idle
  action a1 when a = idle ∧ m1 = free do m1 := A, a := half
  action a2 when a = half ∧ m2 = free do m2 := A, a := running
  action adone when a = running do m1 := free, m2 := free, a := idle
  action b1 when b = idle ∧ m2 = free do m2 := B, b := half
  action b2 when b = half ∧ m1 = free do m1 := B, b := running
  action bdone when b = running do m1 := free, m2 := free, b := idle
)`);
    m("deadlock(Incremental)", { step: 0 });
    md(r`‹deadlock› finds a reachable state with no action enabled (the systems course's lesson 5): each job holds half of what it needs, and neither will let go. Claiming both machines in one commit, or neither, removes the state where a job holds half:`);
    m(`let Gang = system(
  var m1 in {free, A, B}
  var m2 in {free, A, B}
  var a in {idle, running}
  var b in {idle, running}
  init m1 = free ∧ m2 = free ∧ a = idle ∧ b = idle
  action aclaim when a = idle ∧ m1 = free ∧ m2 = free do m1 := A, m2 := A, a := running
  action adone when a = running do m1 := free, m2 := free, a := idle
  action bclaim when b = idle ∧ m1 = free ∧ m2 = free do m1 := B, m2 := B, b := running
  action bdone when b = running do m1 := free, m2 := free, b := idle
)`);
    m("deadlock(Gang)");
    md(r`All-or-nothing makes a bigger atomic step, so it conflicts more often: a commit that needs ten machines fails if any one of them changed. Incremental commits conflict less and can strand half a job. Omega offers both, per transaction, and leaves the choice to the scheduler that knows what its job needs.`);
    sec("An escrow of quotas");
    md(r`Omega keeps "is there room?" correct by checking it at one instant. The escrow method goes further: it changes the question into one that needs no instant at all. Split the machine's capacity into **quotas**, one per scheduler, each a share that scheduler may spend alone. "Is there room?" becomes "is there room *in my quota*?", and a scheduler's own quota is something only it spends, so it always knows the answer exactly, or errs on the safe side.

‹replicas(escrow N; …)› is that design as a CRDT, a **bounded counter**: a capacity of ‹N› split evenly between the replicas; ‹use› takes a unit of the replica's quota, ‹free› returns one, and ‹give r› hands a unit of quota to ‹r›. A replica refuses, by itself, a use its quota does not cover. The same schedule as before, with room for two, and ‹a› trying a second task:`);
    m(`replicas(escrow 2; a, b
  a: use
  b: use
  a: use
  a -> b
  b -> a
)`, { work: true });
    md(r`Two in use, on a machine with room for two, and ‹a›'s second use was refused without asking anyone. The state is three G-Counters (uses, frees, and gifts between each pair), merged by the entrywise maximum as every type here is, so the main theorem applies as it is: replicas that have seen the same updates agree. A gift has to travel before it can be spent:`);
    m(`replicas(escrow 2; a, b
  b: give a
  a: use
  a: use
  b -> a
  a: use
)`, { work: true });
    md(r`‹a›'s second use came before ‹b›'s gift reached it, so ‹a› refused it: it can only spend what it knows it has. After the merge, it spends ‹b›'s unit.`);
    md(r`
> [!definition] Invariant confluence
> An invariant is **I-confluent** when any two states that satisfy it, reached from a common state that satisfies it, merge into a state that satisfies it (Bailis, Fekete, Franklin, Ghodsi, Hellerstein and Stoica, *Coordination Avoidance in Database Systems*, 2015). Exactly the I-confluent invariants can be kept without coordination. "In use ≤ capacity" over a shared count is not: the overcommitted merge above. "Each scheduler within its quota", with the quotas adding up to at most the capacity, is.
`);
    md(r`The price is **stranded capacity**: a unit in an idle scheduler's quota is a unit a busy one cannot use until quota is moved, and moving quota is the one thing that needs agreement between two schedulers. Escrow wins when the bound is far from being reached, or quotas can be moved ahead of demand; checking at commit time, as Omega does, wins when the cluster runs close to full and any scheduler may need any machine.`);
    sec("In Lean");
    md(r`The two kinds of question, in Lean: "is the task placed?" looks for a claim, and stays true as claims arrive; "is the machine free?" looks for the absence of one, and does not.`);
    lean(r`namespace Sched

/-- A claim: a task placed on a machine. -/
structure Claim where
  task : Nat
  machine : Nat
  deriving DecidableEq, Repr

/-- Has the task been placed? A question about what is there. -/
def placed (log : List Claim) (t : Nat) : Bool := log.any (·.task == t)

/-- Is the machine free? A question about what is not there. -/
def free (log : List Claim) (m : Nat) : Bool := log.all (·.machine != m)

/-- Learning more claims never turns "placed" from true to false. -/
theorem placed_mono (log more : List Claim) (t : Nat) (h : placed log t = true) :
    placed (log ++ more) t = true := by
  unfold placed at h ⊢
  rw [List.any_append, h, Bool.true_or]

/-- "Free" can: one more claim, and the answer goes from yes to no. -/
example : free [] 1 = true ∧ free [⟨7, 1⟩] 1 = false := by decide

end Sched`);
    md(r`Two schedulers' counts of units on one machine, a G-Counter with a slot each, merged slot by slot. The invariant is that the machine is not overcommitted:`);
    lean(r`namespace Sched

structure Used where
  a : Nat
  b : Nat
  deriving DecidableEq, Repr

def Used.merge (s t : Used) : Used := ⟨max s.a t.a, max s.b t.b⟩
def Used.total (s : Used) : Nat := s.a + s.b

/-- The machine is not overcommitted. -/
def fits (cap : Nat) (s : Used) : Prop := s.total ≤ cap

instance (cap : Nat) (s : Used) : Decidable (fits cap s) := inferInstanceAs (Decidable (_ ≤ _))

/-- Escrow: each scheduler keeps within its own quota. -/
def withinQuota (qa qb : Nat) (s : Used) : Prop := s.a ≤ qa ∧ s.b ≤ qb

end Sched`);
    lx(r`theorem Sched.overcommit : Sched.fits 1 ⟨1, 0⟩ ∧ Sched.fits 1 ⟨0, 1⟩ ∧ ¬ Sched.fits 1 (Sched.Used.merge ⟨1, 0⟩ ⟨0, 1⟩) := by`, r`Prove that "not overcommitted" is not I-confluent: two states that fit a machine with room for one merge into one that does not.`, r`  decide`, [
      r`Every part is a statement about small numbers: ‹decide› computes it.`,
    ]);
    lx(r`theorem Sched.escrow_fits (cap qa qb : Nat) (hq : qa + qb ≤ cap) (s : Sched.Used) (h : Sched.withinQuota qa qb s) :
    Sched.fits cap s := by`, r`Prove the escrow's promise: if each scheduler is within its quota and the quotas add up to at most the capacity, the machine is not overcommitted.`, r`  unfold Sched.fits Sched.Used.total
  unfold Sched.withinQuota at h
  omega`, [
      r`Unfold ‹fits› and ‹Used.total› in the goal, and ‹withinQuota› in ‹h›: what is left is arithmetic.`,
      r`‹omega› adds the two quota bounds for you.`,
    ]);
    lx(r`theorem Sched.merge_within (qa qb : Nat) (s t : Sched.Used) (hs : Sched.withinQuota qa qb s) (ht : Sched.withinQuota qa qb t) :
    Sched.withinQuota qa qb (s.merge t) := by`, r`Prove that "within quota" is I-confluent: two states within the quotas merge into one within them.`, r`  unfold Sched.withinQuota Sched.Used.merge at *
  simp only
  omega`, [
      r`Unfold ‹withinQuota› and ‹Used.merge› everywhere (‹at *›), then ‹simp only› to read the fields of the merged state.`,
      r`The maximum of two numbers below a bound is below it: ‹omega› knows ‹max›.`,
    ]);
    lx(r`theorem Sched.useA_within (qa qb : Nat) (s : Sched.Used) (h : Sched.withinQuota qa qb s) (hc : Sched.canUseA qa s = true) :
    Sched.withinQuota qa qb { s with a := s.a + 1 } := by`, r`Write the local test ‹canUseA›: may scheduler ‹a› place one more unit, looking only at its own slot and its quota? The statement says that a use the test allows keeps ‹a› within its quota; the proof is written for you.`, r`  unfold Sched.canUseA at hc
  unfold Sched.withinQuota at *
  simp only [decide_eq_true_eq] at hc
  exact ⟨show s.a + 1 ≤ qa by omega, h.2⟩`, [
      r`One more unit keeps ‹a› within its quota when what it has used so far is below the quota.`,
      r`‹def Sched.canUseA (qa : Nat) (s : Sched.Used) : Bool := s.a < qa›`,
    ], { start: r`  unfold Sched.canUseA at hc
  unfold Sched.withinQuota at *
  simp only [decide_eq_true_eq] at hc
  exact ⟨show s.a + 1 ≤ qa by omega, h.2⟩`, def: { start: "def Sched.canUseA (qa : Nat) (s : Sched.Used) : Bool := sorry", solution: "def Sched.canUseA (qa : Nat) (s : Sched.Used) : Bool := s.a < qa", forbid: ["true"] } });
    sec("Exercises");
    ex(`replicas(escrow 3; a, b
  a: use
  a: use
  a: use
  b: use
  a -> b
  b -> a
)`, r`A capacity of 3 between two schedulers, so ‹a›'s quota is 2 and ‹b›'s is 1. ‹a› tries three tasks and ‹b› one, then they sync. How many units are in use, as each reads it?`, [
      r`‹a›'s third use is refused: its quota is 2.`,
      r`After the syncs both know of ‹a›'s 2 and ‹b›'s 1.`,
    ]);
    ex("invariant(Naive, ¬(a = placed ∧ b = placed))", r`In ‹Naive›, can both schedulers end up placed on the machine with room for one? Answer ‹true› if never, ‹false› if they can.`, [
      r`The invariant run above ends with ‹used = 2›: who placed?`,
    ], { hide: true });
    ex("reach(Cas, a = placed ∧ b = placed)", r`In ‹Cas›, can both schedulers end up placed? Answer ‹true› or ‹false›.`, [
      r`The machine has room for one, and every commit checks the sequence number.`,
    ], { hide: true });
    ex("deadlock(Gang)", r`Can two all-or-nothing jobs leave each other waiting forever? Answer ‹true› or ‹false›.`, [
      r`A job claims both machines or neither, so no state has a job holding one of them.`,
    ], { hide: true });
    md(r`
> [!summary]
> By CALM, the monotone part of a scheduler (tasks submitted, claims made, "has it been placed?") needs no coordination; "is there room?" asks about the absence of claims, and does. Omega keeps the scheduling itself coordination-free and puts that question into one atomic step, a commit checked against per-machine sequence numbers, retried on conflict; fine- or coarse-grained checks and incremental or all-or-nothing commits trade retries against guarantees. An escrow of quotas turns the question into an I-confluent one, each scheduler within its own share, and needs coordination only to move quota.
`);
  });
}, { leanPrelude: true });

// ---------------------------------------------------------------------------------------------------
// Course 3. Systems are written over several lines (Shift+Enter in a cell), as a specification is.
const FENCE = "`".repeat(3);
/** Two threads add one to a shared ‹x›: each reads it into a copy (‹a›, ‹b›), then writes the copy plus one. */
const LOST = `let Inc = system(
  var x in 0..2
  var a in 0..2
  var b in 0..2
  var p in {read, write, done}
  var q in {read, write, done}
  init x = 0 ∧ a = 0 ∧ b = 0 ∧ p = read ∧ q = read
  action pread when p = read do a := x, p := write
  action pwrite when p = write do x := a + 1, p := done
  action qread when q = read do b := x, q := write
  action qwrite when q = write do x := b + 1, q := done
)`;
const COUNTER = `let C = system(
  var x in 0..3
  var y in 0..3
  init x = 0 ∧ y = 0
  action inc when x < 3 do x := x + 1
  action move when x > 0 ∧ y < 3 do x := x - 1, y := y + 1
)`;
const RACE = `let Race = system(
  var p in {idle, checked, crit}
  var q in {idle, checked, crit}
  var lock in bool
  init p = idle ∧ q = idle ∧ lock = false
  action pcheck when p = idle ∧ lock = false do p := checked
  action pset when p = checked do lock := true, p := crit
  action pexit when p = crit do p := idle, lock := false
  action qcheck when q = idle ∧ lock = false do q := checked
  action qset when q = checked do lock := true, q := crit
  action qexit when q = crit do q := idle, lock := false
)`;
const LOCKS = `let Fix = system(
  var p in {idle, crit}
  var q in {idle, crit}
  var lock in bool
  init p = idle ∧ q = idle ∧ lock = false
  action penter when p = idle ∧ lock = false do lock := true, p := crit
  action pexit when p = crit do p := idle, lock := false
  action qenter when q = idle ∧ lock = false do lock := true, q := crit
  action qexit when q = crit do q := idle, lock := false
)`;
/** Raise your flag, then wait until the other's is down. */
const FLAGS = `let Flags = system(
  var p in {idle, want, crit}
  var q in {idle, want, crit}
  var fp in bool
  var fq in bool
  init p = idle ∧ q = idle ∧ fp = false ∧ fq = false
  action pwant when p = idle do fp := true, p := want
  action penter when p = want ∧ fq = false do p := crit
  action pexit when p = crit do fp := false, p := idle
  action qwant when q = idle do fq := true, q := want
  action qenter when q = want ∧ fp = false do q := crit
  action qexit when q = crit do fq := false, q := idle
)`;
/** Peterson's algorithm: raise your flag, give the other the turn, and wait until its flag is down or the turn is yours.
 *  `f` prefixes every action (‹fair ›); `swap` writes the turn before the flag, the order that fails. */
const peterson = (name, f = "", swap = false) => `let ${name} = system(
  var p in {idle, flag, wait, crit}
  var q in {idle, flag, wait, crit}
  var fp in bool
  var fq in bool
  var turn in {P, Q}
  init p = idle ∧ q = idle ∧ fp = false ∧ fq = false ∧ turn = P
${swap ? `  ${f}action pyield when p = idle do turn := Q, p := flag
  ${f}action pflag when p = flag do fp := true, p := wait` : `  ${f}action pflag when p = idle do fp := true, p := flag
  ${f}action pyield when p = flag do turn := Q, p := wait`}
  ${f}action penter when p = wait ∧ (fq = false ∨ turn = P) do p := crit
  ${f}action pexit when p = crit do fp := false, p := idle
${swap ? `  ${f}action qyield when q = idle do turn := P, q := flag
  ${f}action qflag when q = flag do fq := true, q := wait` : `  ${f}action qflag when q = idle do fq := true, q := flag
  ${f}action qyield when q = flag do turn := P, q := wait`}
  ${f}action qenter when q = wait ∧ (fp = false ∨ turn = Q) do q := crit
  ${f}action qexit when q = crit do fq := false, q := idle
)`;
const waiter = (name, fairness) => `let ${name} = system(
  var p in {idle, crit}
  var q in {wait, crit}
  var lock in bool
  init p = idle ∧ q = wait ∧ lock = false
  action penter when p = idle ∧ lock = false do lock := true, p := crit
  action pexit when p = crit do p := idle, lock := false
  ${fairness}action qenter when q = wait ∧ lock = false do lock := true, q := crit
)`;
/** A client that tries a request at most twice over a network that loses requests and replies. With `dedup`, the
 *  server remembers that it has applied the request and only replies to a repeat. */
const client = (name, dedup) => `let ${name} = system(
  var tries in 0..2
  var req in bool
  var applied in 0..2
${dedup ? "  var seen in bool\n" : ""}  var reply in {none, flying, got}
  init tries = 0 ∧ req = false ∧ applied = 0${dedup ? " ∧ seen = false" : ""} ∧ reply = none
  action send when tries < 2 ∧ req = false ∧ reply ≠ got do tries := tries + 1, req := true
  action lose when req = true do req := false
${dedup ? `  action deliver when req = true ∧ seen = false do req := false, applied := applied + 1, seen := true, reply := flying
  action again when req = true ∧ seen = true do req := false, reply := flying` : `  action deliver when req = true do req := false, applied := applied + 1, reply := flying`}
  action loseReply when reply = flying do reply := none
  action gotReply when reply = flying do reply := got
)`;
const TWO = "let Two = system(var a in 0..2; var b in 0..2; init a = 0 ∧ b = 0; action ta when a < 2 do a := a + 1; action tb when b < 2 do b := b + 1)";
const SUM = "let Sum = system(var s in 0..4; init s = 0; action t when s < 4 do s := s + 1)";
const TS_LEAN = r`/-- A transition system on states σ: which states are initial, and which steps are allowed. -/
structure TS (σ : Type) where
  init : σ → Prop
  step : σ → σ → Prop

/-- The states a system can reach: an initial state, or a step from a reachable one. -/
inductive Reachable {σ : Type} (T : TS σ) : σ → Prop where
  | init {s : σ} : T.init s → Reachable T s
  | step {s t : σ} : Reachable T s → T.step s t → Reachable T t`;

/** Lesson 4's table of locks, one per key, made on demand: a job looks up the key's lock (`get`), making one if there
 *  is none (`new`), waits on it, works, and on the way out removes the entry (`done`: release and remove as one step).
 *  A lock is held when a job is inside with it; a new lock is the lowest name the other job does not hold. */
const keyedJob = (j, o) => `  action ${j}get when ${j} = idle ∧ tab ≠ 0 do l${j} := tab, ${j} := got
  action ${j}new when ${j} = idle ∧ tab = 0 ∧ l${o} ≠ 1 do tab := 1, l${j} := 1, ${j} := got
  action ${j}new2 when ${j} = idle ∧ tab = 0 ∧ l${o} = 1 do tab := 2, l${j} := 2, ${j} := got
  action ${j}wait when ${j} = got ∧ ¬(${o} = crit ∧ l${o} = l${j}) do ${j} := crit
  action ${j}done when ${j} = crit do tab := 0, l${j} := 0, ${j} := idle`;
const KEYED = `let Keyed = system(
  var p in {idle, got, crit}
  var q in {idle, got, crit}
  var lp in 0..2
  var lq in 0..2
  var tab in 0..2
  init p = idle ∧ q = idle ∧ lp = 0 ∧ lq = 0 ∧ tab = 0
${keyedJob("p", "q")}
${keyedJob("q", "p")}
)`;
/** The same table with a check after the take: a job that holds its lock looks at the table again and goes in only if
 *  the entry still names that lock (`ok`); otherwise it releases and starts over (`retry`). On the way out it removes
 *  the entry, then releases; with `swap`, it releases, then removes. A lock is held from the take to the release. */
const checkedJob = (j, o, swap) => `  action ${j}get when ${j} = idle ∧ tab ≠ 0 do l${j} := tab, ${j} := got
  action ${j}new when ${j} = idle ∧ tab = 0 ∧ l${o} ≠ 1 do tab := 1, l${j} := 1, ${j} := got
  action ${j}new2 when ${j} = idle ∧ tab = 0 ∧ l${o} = 1 do tab := 2, l${j} := 2, ${j} := got
  action ${j}wait when ${j} = got ∧ ¬((${o} = took ∨ ${o} = crit${swap ? "" : ` ∨ ${o} = out`}) ∧ l${o} = l${j}) do ${j} := took
  action ${j}ok when ${j} = took ∧ tab = l${j} do ${j} := crit
  action ${j}retry when ${j} = took ∧ tab ≠ l${j} do l${j} := 0, ${j} := idle
${swap ? `  action ${j}release when ${j} = crit do ${j} := out
  action ${j}remove when ${j} = out do tab := 0, l${j} := 0, ${j} := idle` : `  action ${j}remove when ${j} = crit do tab := 0, ${j} := out
  action ${j}release when ${j} = out do l${j} := 0, ${j} := idle`}`;
const checked = (name, swap = false) => `let ${name} = system(
  var p in {idle, got, took, crit, out}
  var q in {idle, got, took, crit, out}
  var lp in 0..2
  var lq in 0..2
  var tab in 0..2
  init p = idle ∧ q = idle ∧ lp = 0 ∧ lq = 0 ∧ tab = 0
${checkedJob("p", "q", swap)}
${checkedJob("q", "p", swap)}
)`;
/** The table with a count of the jobs using the entry, raised in the same step as the lookup; the last job out
 *  removes the entry. */
const countedJob = (j, o) => `  action ${j}get when ${j} = idle ∧ tab ≠ 0 do l${j} := tab, n := n + 1, ${j} := got
  action ${j}new when ${j} = idle ∧ tab = 0 ∧ l${o} ≠ 1 do tab := 1, l${j} := 1, n := 1, ${j} := got
  action ${j}new2 when ${j} = idle ∧ tab = 0 ∧ l${o} = 1 do tab := 2, l${j} := 2, n := 1, ${j} := got
  action ${j}wait when ${j} = got ∧ ¬(${o} = crit ∧ l${o} = l${j}) do ${j} := crit
  action ${j}leave when ${j} = crit ∧ n > 1 do n := n - 1, l${j} := 0, ${j} := idle
  action ${j}last when ${j} = crit ∧ n = 1 do n := 0, tab := 0, l${j} := 0, ${j} := idle`;
const COUNTED = `let Counted = system(
  var p in {idle, got, crit}
  var q in {idle, got, crit}
  var lp in 0..2
  var lq in 0..2
  var tab in 0..2
  var n in 0..2
  init p = idle ∧ q = idle ∧ lp = 0 ∧ lq = 0 ∧ tab = 0 ∧ n = 0
${countedJob("p", "q")}
${countedJob("q", "p")}
)`;

course("systems", "Transition systems, invariants and temporal logic",
  "A lost update as a path in a graph of states; invariants with counterexample traces and inductive proofs; a lock that fails and Peterson's that does not; one lock per key, and the gap between two atomic calls; safety and liveness under fairness; temporal logic as fixed points; happens-before, effectively-once delivery and refinement; rewriting systems, and retries under failure.",
  "Distributed systems", (add, app) => {

  add("01-state-machines.chalk", "State machines and executions", "Two threads that lose an update: a system as variables, an initial state and guarded actions, and its graph of reachable states as every interleaving at once.", ({ sec, md, m, ex, lean, lx }) => {
    sec("State machines and executions");
    md(r`
> [!goal]
> Find the order of steps in which two threads lose an update, by drawing every order at once.
`);
    md(r`Two threads each add one to a shared counter ‹x›, which starts at 0. Each does it as a processor does: read ‹x› into a copy of its own, then write back the copy plus one. When both have finished, ‹x› is 2.`);
    md(r`
> [!try]
> Is it? Each thread takes two steps, so there are six orders of the four steps. Before reading on, find one that leaves $x = 1$.
`);
    sec("A model");
    md(r`Write down only what the question needs: the shared ‹x›; each thread's copy, ‹a› for thread ‹p› and ‹b› for ‹q›; and where each thread is (‹read›, ‹write›, ‹done›). Each step is an **action**: a **guard**, when it may happen, and **updates**, what it changes, all at once. (In a cell, Shift+Enter starts a new line; Enter runs it.)`);
    m(LOST);
    md(r`Run ‹p› to the end, then ‹q›:`);
    m("trace(Inc; pread, pwrite, qread, qwrite)", { step: 0 });
    md(r`Now let both read before either writes:`);
    m("trace(Inc; pread, qread, pwrite, qwrite)", { step: 0 });
    md(r`Both copied 0 and both wrote 1: ‹q›'s write erased ‹p›'s. This is a **lost update**. Running the program a thousand times may never show it: the scheduler has to switch threads between a read and the write after it.`);
    md(r`A step whose guard fails cannot be taken: ‹q› cannot write before it has read.`);
    m("trace(Inc; qwrite)");
    sec("Every interleaving at once");
    md(r`Rather than try the six orders one at a time, draw every state the threads can be in and every step between them. The graph is drawn in rows: the initial state on top, each row one step further.`);
    m("states(Inc)");
    md(r`Each path down from the top is one order. The six orders share most of their states, so 13 states and 14 steps hold all of them. Three states end the graph: two with $x = 2$, one with $x = 1$. With a large graph we would not look; we would ask:`);
    m("reach(Inc, p = done ∧ q = done ∧ x = 1)", { step: 0 });
    md(r`The search goes breadth-first, row by row, so the first path it finds is a shortest one: here four steps, the second order we ran.`);
    md(r`
> [!definition] Transition system
> A **state** gives each variable a value. A **transition system** says which states are **initial** and which **steps** from one state to the next are allowed; actions describe the steps. An **execution** is a sequence of states, each a step from the one before. A state is **reachable** when some execution from an initial state gets there.
`);
    sec("In Lean");
    md(r`The same notions as definitions: a system is its initial predicate and its step relation, and reachability is the least set that contains the initial states and is closed under steps.`);
    lean(TS_LEAN);
    lean(r`/-- A counter that counts up to 3. -/
def counter : TS Nat where
  init s := s = 0
  step s t := s < 3 ∧ t = s + 1`);
    lx(`theorem counter_reaches_two : Reachable counter 2 := by`, r`Prove that the counter can reach 2: build the execution.`, `  exact .step (.step (.init rfl) ⟨by decide, rfl⟩) ⟨by decide, rfl⟩`, [
      r`Start from ‹.init rfl› (0 is initial), then take two ‹.step›s.`,
      r`Each step needs a proof of ‹s < 3 ∧ t = s + 1›: ‹⟨by decide, rfl⟩›.`,
    ]);
    sec("Exercises");
    md(r`Answer ‹true› or ‹false›.`);
    ex("reach(Inc, p = done ∧ q = done ∧ x = 0)", r`Can both threads finish and leave $x = 0$?`, [r`Every write writes a copy plus one.`]);
    md(r`Three threads, ‹p›, ‹q› and ‹r›, with copies ‹a›, ‹b› and ‹c›:`);
    m(`let Inc3 = system(
  var x in 0..3
  var a in 0..3
  var b in 0..3
  var c in 0..3
  var p in {read, write, done}
  var q in {read, write, done}
  var r in {read, write, done}
  init x = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 ∧ p = read ∧ q = read ∧ r = read
  action pread when p = read do a := x, p := write
  action pwrite when p = write do x := a + 1, p := done
  action qread when q = read do b := x, q := write
  action qwrite when q = write do x := b + 1, q := done
  action rread when r = read do c := x, r := write
  action rwrite when r = write do x := c + 1, r := done
)`);
    ex("reach(Inc3, p = done ∧ q = done ∧ r = done ∧ x = 1)", r`Predict, then check: can all three finish with $x = 1$, two of the three increments lost?`, [r`One stale copy, written last, erases everything written since it was read.`], { hide: true });
    md(r`
> [!summary]
> A system is variables, initial states and guarded actions. Its graph of reachable states holds every interleaving of its steps at once, and a breadth-first search through it finds a shortest path to any state we ask for: here, the lost update.
`);
    md(r`
> [!note] Application: TCP's handshake
> A network protocol is a state machine too. [TCP as a state machine](#course=systems&lesson=1&app=1), an optional notebook beside this lesson, models the handshake that opens a TCP connection, and finds what a lost segment does to it.
`);
    md(r`$x = 2$ at the end is not guaranteed. What *is* guaranteed in every reachable state, and how can we know it when the graph is too large to draw? That is the next lesson.`);
  });

  app("01a-tcp.chalk", "TCP as a state machine", "The handshake that opens a TCP connection as a system: its executions, what each end can know, the deadlocks a lost segment causes, and the timers that remove them, in the engine and in Lean.", ({ sec, md, m, ex, lean, lx }) => {
    /** The handshake on a network that delivers everything: a state per end, and a flag per segment in flight. */
    const tcp = (name, extra = "") => `let ${name} = system(
  var c in {closed, synsent, estab}
  var s in {listen, synrcvd, estab}
  var syn in bool
  var synack in bool
  var ack in bool
  init c = closed ∧ s = listen ∧ syn = false ∧ synack = false ∧ ack = false
  action connect when c = closed do syn := true, c := synsent
  action accept when s = listen ∧ syn = true do syn := false, synack := true, s := synrcvd
  action confirm when c = synsent ∧ synack = true do synack := false, ack := true, c := estab
  action finish when s = synrcvd ∧ ack = true do ack := false, s := estab${extra}
)`;
    const LOSS = `
  action loseSyn when syn = true do syn := false
  action loseSynack when synack = true do synack := false
  action loseAck when ack = true do ack := false`;
    const TIMERS = `
  action resendSyn when c = synsent do syn := true
  action resendSynack when s = synrcvd do synack := true
  action reaccept when s = synrcvd ∧ syn = true do syn := false, synack := true
  action reconfirm when c = estab ∧ synack = true do synack := false, ack := true`;
    const OPEN = `
  action stale when s = estab ∧ syn = true do syn := false
  action talk when c = estab ∧ s = estab ∧ synack = false do c := estab`;
    sec("TCP as a state machine");
    md(r`
> [!goal]
> Model the handshake that opens a TCP connection as a system: read off its executions, find what each end can and cannot know about the other, and find what a lost segment does to it.
`);
    md(r`An application of lesson 1, outside the course's order: nothing later depends on it. It uses lesson 1's ‹system›, ‹trace›, ‹states› and ‹reach›, and one command from lesson 5, ‹deadlock›, which is explained where it is used. The last section uses Lean as lesson 1 does.`);
    md(r`Before two programs exchange data over TCP, they agree that a connection exists, with three messages, called **segments**. The client sends a **SYN** ("I would like to talk"). The server answers with a **SYN-ACK** ("I got that, and I would like to talk too"). The client answers with an **ACK** ("I got yours"). Each end has a state, and moves on when a segment reaches it:

- the client: ‹CLOSED›, then ‹SYN-SENT› once it has sent its SYN, then ‹ESTABLISHED› once the SYN-ACK arrives;
- the server: ‹LISTEN›, waiting for anyone, then ‹SYN-RECEIVED› once a SYN arrives and it has answered, then ‹ESTABLISHED› once the ACK arrives.

These are the state names of the TCP standard (RFC 9293), which also has states for closing a connection; the opening is enough to see the ideas.`);
    sec("A model");
    md(r`The variables: ‹c›, where the client is; ‹s›, where the server is; and a flag per kind of segment, true while one is in flight. Each action is one end acting on what has reached it:`);
    m(tcp("Hs"));
    md(r`The handshake, in order:`);
    m("trace(Hs; connect, accept, confirm, finish)", { step: 0 });
    m("states(Hs)");
    md(r`Five states in a row: on a network that delivers every segment, the handshake can happen in only one order, since each end waits for the other's segment before it acts.`);
    sec("What each end knows");
    md(r`
> [!try]
> The client becomes established when the SYN-ACK arrives. Can the server be established while the client is not? Can the client be established while the server is not?
`);
    m("reach(Hs, s = estab ∧ c ≠ estab)");
    m("reach(Hs, c = estab ∧ s ≠ estab)", { step: 0 });
    md(r`The server is never ahead: it becomes established only on the ACK, which the client sends as it becomes established. The client is ahead for a while, with its ACK in flight. Neither end sees the other's state; each knows only the segments that reached it, so a handshake can make the two agree only *eventually*, and the one that learns last is the server. Real TCP lets the client send data at once, and a server in ‹SYN-RECEIVED› accepts data that arrives with or after the ACK.`);
    sec("A network that loses segments");
    md(r`A real network drops packets. Add an action per kind of segment that loses the one in flight:`);
    m(tcp("Lossy", LOSS));
    m("states(Lossy)");
    md(r`
> [!try]
> The server's SYN-ACK is lost. What does each end do next?
`);
    m("reach(Lossy, c = synsent ∧ s = synrcvd ∧ syn = false ∧ synack = false ∧ ack = false)", { step: 0 });
    md(r`Nothing. The client waits for a SYN-ACK, the server waits for an ACK, and neither segment exists. Lesson 5's ‹deadlock(S)› asks for a reachable state in which no action is enabled at all; the shortest is a lost SYN:`);
    m("deadlock(Lossy)", { step: 0 });
    md(r`
> [!mistake]
> The state where both ends are established has no step either: a model of something that finishes ends in a deadlock, the one you meant. A deadlock is a bug only when it is not where you meant to end, so the model below gives the open connection a step of its own, its traffic.
`);
    sec("Timers");
    md(r`TCP's fix is a **timer**: an end waiting for an answer sends its segment again when the timer runs out. Sending again makes duplicates, and each end needs a rule for a segment it has seen before: a server in ‹SYN-RECEIVED› that gets a SYN again answers with a SYN-ACK again; an established client that gets a SYN-ACK again answers with an ACK again; an established server ignores a late SYN. Once both are established the connection carries data, modelled by ‹talk›, a step that changes nothing.`);
    m(tcp("Retry", LOSS + TIMERS + OPEN));
    m("states(Retry)");
    m("deadlock(Retry)");
    md(r`No reachable state is a dead end any more, and the server is still never ahead of the client, duplicates and all:`);
    m("reach(Retry, s = estab ∧ c ≠ estab)");
    md(r`
> [!mistake]
> "No dead end" is not "the handshake finishes". The network may lose every SYN the client sends, for ever: an execution that never stops and never connects. To say that the connection *eventually* opens, the model has to assume that a segment sent again and again is eventually delivered. That is a fairness assumption, lesson 5's subject.
`);
    sec("In Lean");
    md(r`The same handshake with lesson 1's ‹TS›. One segment is in flight at a time, so the wire is one value. The steps from a state are a list, and a step is a member of it, which ‹decide› can check.`);
    lean(r`/-- Where the client is. -/
inductive Cli where
  | closed | synSent | estab
  deriving DecidableEq, Repr

/-- Where the server is. -/
inductive Srv where
  | listen | synRcvd | estab
  deriving DecidableEq, Repr

/-- The segment in flight, if any. -/
inductive Seg where
  | none | syn | synAck | ack
  deriving DecidableEq, Repr

/-- A state of the connection: each end, and the wire. -/
structure Conn where
  c : Cli
  s : Srv
  wire : Seg
  deriving DecidableEq, Repr

/-- The steps from a state: the client starts, and each end answers the segment that reaches it. -/
def Conn.next : Conn → List Conn
  | ⟨.closed, s, .none⟩ => [⟨.synSent, s, .syn⟩]
  | ⟨c, .listen, .syn⟩ => [⟨c, .synRcvd, .synAck⟩]
  | ⟨.synSent, s, .synAck⟩ => [⟨.estab, s, .ack⟩]
  | ⟨c, .synRcvd, .ack⟩ => [⟨c, .estab, .none⟩]
  | _ => []

def Conn.start : Conn := ⟨.closed, .listen, .none⟩

/-- The handshake as a transition system. -/
def handshake : TS Conn where
  init t := t = Conn.start
  step t u := u ∈ t.next

#eval Conn.start.next`);
    md(r`That the handshake can complete is a reachability proof, built backwards from the end as in lesson 1: each ‹.step› names the state before it, and ‹decide› checks that the step is one of ‹next›'s.`);
    lean(r`theorem handshake_completes : Reachable handshake ⟨.estab, .estab, .none⟩ := by
  refine .step (s := ⟨.estab, .synRcvd, .ack⟩) ?_ (show _ ∈ Conn.next _ by decide)
  refine .step (s := ⟨.synSent, .synRcvd, .synAck⟩) ?_ (show _ ∈ Conn.next _ by decide)
  refine .step (s := ⟨.synSent, .listen, .syn⟩) ?_ (show _ ∈ Conn.next _ by decide)
  refine .step (s := Conn.start) ?_ (show _ ∈ Conn.next _ by decide)
  exact .init rfl`);
    md(r`An execution can also be written down as a list of states and checked by running a function, which is how a test of a protocol works:`);
    lean(r`/-- ts is an execution of the steps next: it begins at the start, and each state is a step from the one before. -/
def isExecution (next : Conn → List Conn) : List Conn → Bool
  | [] => false
  | t :: ts => t == Conn.start && go t ts
where
  go : Conn → List Conn → Bool
    | _, [] => true
    | t, u :: us => (next t).contains u && go u us`);
    lx(r`theorem handshakeRun_ok : isExecution Conn.next handshakeRun = true ∧ handshakeRun.getLast? = some ⟨.estab, .estab, .none⟩ := by`, r`Define ‹handshakeRun›, the list of the five states of a complete handshake, from ‹Conn.start› to both ends established. The proof is given: ‹decide› runs ‹isExecution›.`, r`  decide`, [
      r`Each state is one step from the one before: the wire carries ‹.syn›, then ‹.synAck›, then ‹.ack›.`,
      r`‹[⟨.closed, .listen, .none⟩, ⟨.synSent, .listen, .syn⟩, ⟨.synSent, .synRcvd, .synAck⟩, ⟨.estab, .synRcvd, .ack⟩, ⟨.estab, .estab, .none⟩]›`,
    ], { start: "  decide", def: { start: "def handshakeRun : List Conn := sorry", solution: "def handshakeRun : List Conn :=\n  [⟨.closed, .listen, .none⟩, ⟨.synSent, .listen, .syn⟩, ⟨.synSent, .synRcvd, .synAck⟩, ⟨.estab, .synRcvd, .ack⟩, ⟨.estab, .estab, .none⟩]", forbid: [] } });
    md(r`A network that may lose the segment in flight adds one step from every state with something on the wire:`);
    lean(r`def Conn.nextLossy (t : Conn) : List Conn :=
  t.next ++ (if t.wire = .none then [] else [{ t with wire := .none }])`);
    lx(r`theorem lostRun_ok : isExecution Conn.nextLossy lostRun = true ∧ lostRun.getLast? = some ⟨.synSent, .synRcvd, .none⟩ := by`, r`Define ‹lostRun›, an execution on the lossy network that ends with the SYN-ACK lost: the client in ‹SYN-SENT›, the server in ‹SYN-RECEIVED›, nothing on the wire.`, r`  decide`, [
      r`Three steps of the handshake's, then the loss: the wire goes from ‹.synAck› to ‹.none›.`,
    ], { start: "  decide", def: { start: "def lostRun : List Conn := sorry", solution: "def lostRun : List Conn :=\n  [⟨.closed, .listen, .none⟩, ⟨.synSent, .listen, .syn⟩, ⟨.synSent, .synRcvd, .synAck⟩, ⟨.synSent, .synRcvd, .none⟩]", forbid: [] } });
    lx(r`theorem lost_synack_dead : Conn.nextLossy ⟨.synSent, .synRcvd, .none⟩ = [] := by`, r`Prove that the state a lost SYN-ACK leaves has no step out of it.`, r`  decide`, [
      r`A statement about one concrete list: ‹decide› computes it.`,
    ]);
    sec("Exercises");
    md(r`Answer ‹true› or ‹false›.`);
    ex("reach(Hs, c = estab ∧ s = listen)", r`On the network that delivers everything, can the client be established while the server is still in ‹LISTEN›?`, [r`Before the client can be established, the server must have answered its SYN.`]);
    ex("reach(Lossy, c = estab ∧ s = synrcvd ∧ ack = false)", r`On the lossy network without timers, can the client be established while the server waits in ‹SYN-RECEIVED› for an ACK that no longer exists?`, [r`Which segment would have to be lost?`], { hide: true });
    md(r`A busy server may give up on a handshake that has gone quiet, to free the memory it holds (a defence against floods of SYNs). It goes back to ‹LISTEN› and forgets the client:`);
    m(tcp("GiveUp", LOSS + TIMERS + `
  action giveUp when s = synrcvd do s := listen, synack := false` + OPEN));
    ex("reach(GiveUp, c = estab ∧ s = listen)", r`Can the client end up established on a connection the server has forgotten?`, [
      r`The client is established as soon as the SYN-ACK arrives. What if the server gives up just then?`,
    ], { hide: true });
    md(r`That state is a **half-open connection**. Real TCP repairs it when the client's next segment reaches a server that knows nothing of the connection: the server answers with a reset, and the client learns the connection is gone.`);
    md(r`
> [!summary]
> A protocol is a transition system: each end's state, the messages in flight, and an action per thing that can happen to them, losses included. Reachability questions say what the two ends can disagree about (the client is ahead, never the server), and a reachable state with no step finds a handshake that waits for ever. Timers remove those states; that the handshake then finishes needs a fairness assumption on the network.
`);
  });

  add("02-invariants.chalk", "Invariants and induction", "What holds in every reachable state: refuted by a shortest trace, proved by one step of induction, and strengthened when that step fails.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Invariants and induction");
    md(r`
> [!goal]
> Check that a property holds in every reachable state, then prove it by looking at one step instead of every state.
`);
    md(r`Lesson 1's threads can lose an update, so "when both are done, $x = 2$" is false. Something weaker should survive: whichever thread writes last writes a copy plus one.`);
    md(r`
> [!try]
> Is "when both are done, $x \ge 1$" true in every reachable state?
`);
    m(LOST);
    m("invariant(Inc, p = done ∧ q = done → x = 2)", { step: 0 });
    m("invariant(Inc, p = done ∧ q = done → x ≥ 1)");
    md(r`‹invariant› turns ‹reach› around: it searches for a state that breaks the formula, and gives a shortest path there when there is one (the lost update again).`);
    md(r`
> [!definition] Invariant
> A state formula is an **invariant** when it holds in every reachable state. A **counterexample** is an execution from an initial state to a state where it fails.
`);
    sec("One step instead of every state");
    md(r`The search visited all 13 reachable states. A real program has billions, and a program whose counter can grow without bound has infinitely many. Ask instead what one step can do. If the formula holds at the start, and no step from a state where it holds can break it, then it holds after one step, so after two, so after any number: in every reachable state.`);
    md(r`
> [!theorem] Proof by induction
> If $I$ holds in every initial state, and every step from a state where $I$ holds leads to one where $I$ holds, then $I$ holds in every reachable state. Such an $I$ is **inductive**.
`);
    md(r`Checking that is local: take any state where $I$ holds, reachable or not, and try every action. Nothing needs to know which states are reachable. Two counters that step together:`);
    m(`let Pair = system(
  var x in 0..6
  var y in 0..6
  init x = 0 ∧ y = 0
  action step when x < 5 do x := x + 1, y := y + 1
)`);
    m("invariant(Pair, y ≤ 5)");
    md(r`
> [!try]
> $y \le 5$ holds in all 6 reachable states. Is it inductive?
`);
    m("inductive(Pair, y ≤ 5)", { work: true });
    md(r`No. The check found $x = 0, y = 5$: $y \le 5$ holds there, and a step makes $y = 6$. No execution reaches that state, but the check does not know that; that is the price of not searching. $y \le 5$ is true, yet too weak to carry itself through a step.`);
    md(r`
> [!mistake]
> The natural repair is to bound $x$ as well. It changes nothing: $x = 0, y = 5$ still satisfies $x \le 5 \land y \le 5$.
`);
    m("inductive(Pair, x ≤ 5 ∧ y ≤ 5)");
    md(r`What rules that state out is the reason $y \le 5$ is true at all: $y$ moves with $x$, and $x$ stops at 5. **Strengthen** the formula with that reason:`);
    m("inductive(Pair, x = y ∧ y ≤ 5)");
    md(r`A stronger formula is easier to prove, because the step may assume more. It is the same move as strengthening the hypothesis of an induction in a proof.`);
    sec("In Lean");
    md(r`The induction principle, proved once for every system:`);
    lx(`theorem invariant_of_inductive {σ : Type} (T : TS σ) (I : σ → Prop)
    (hinit : ∀ s, T.init s → I s) (hstep : ∀ s t, I s → T.step s t → I t) :
    ∀ s, Reachable T s → I s := by`, r`Prove the induction principle for invariants: by induction on reachability.`, `  intro s h
  induction h with
  | init hs => exact hinit _ hs
  | step _ hst ih => exact hstep _ _ ih hst`, [r`‹intro s h›, then ‹induction h› gives a case per constructor of ‹Reachable›.`, r`In the ‹step› case, the hypothesis says ‹I› holds before the step.`]);
    md(r`Applied to lesson 1's counter, whose states are all of ‹Nat›: the proof never asks which of them are reachable.`);
    lean(r`theorem counter_le_three : ∀ s, Reachable counter s → s ≤ 3 := by
  apply invariant_of_inductive
  · intro s hs; simp [counter] at hs; omega
  · intro s t _ hst; simp [counter] at hst; omega`);
    sec("Exercises");
    md(r`A pair where $y$ goes up twice as fast:`);
    m("let Dbl = system(var x in 0..6; var y in 0..12; init x = 0 ∧ y = 0; action step when x < 5 do x := x + 1, y := y + 2)");
    ex("invariant(Dbl, y ≤ 10)", r`Is $y \le 10$ an invariant of ‹Dbl›?`, []);
    ex("inductive(Dbl, y ≤ 10)", r`Is $y \le 10$ inductive?`, [r`Look for a state with $y \le 10$, not reachable, from which a step passes 10.`]);
    ex("inductive(Dbl, y = 2x ∧ x ≤ 5)", r`Strengthen it with what makes it true: is $y = 2x \land x \le 5$ inductive?`, [r`Initially $0 = 2 \cdot 0$; a step adds 1 to $x$ and 2 to $y$, and only when $x < 5$.`]);
    md(r`
> [!summary]
> An invariant holds in every reachable state, and a shortest trace refutes it. An inductive invariant is proved by one step from any state where it holds, reachable or not, so it needs no search. When that step fails at an unreachable state, strengthen the formula with the reason it is true.
`);
    md(r`Lesson 1's bug came from two threads inside the same read-then-write at once. Next: build a lock that lets one in at a time, and let the checker say whether it works.`);
  });

  add("03-mutual-exclusion.chalk", "Mutual exclusion", "A lock built from a check and a take, the race the checker finds, two fixes (an atomic step, and Peterson's flags and turn), and an inductive proof.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Mutual exclusion");
    md(r`
> [!goal]
> Build a lock that lets at most one thread into its critical section, find what is wrong with the first attempts from the checker's traces, and prove the fix.
`);
    md(r`The lost update needs both threads between a read and a write. Make that stretch a **critical section** that at most one thread may be in. The obvious lock: look at it, and if it is free, take it. Two threads, one lock:`);
    m(RACE);
    md(r`
> [!try]
> Can both threads get in? If so, in how few steps?
`);
    m("invariant(Race, ¬(p = crit ∧ q = crit))", { step: 0 });
    md(r`Both look while the lock is free, then both take it: **check, then act**, with a gap between. It is lesson 1's bug again, one level up: reading the lock and writing it are separate steps.`);
    sec("Closing the gap");
    md(r`Make the check and the take one action, as a compare-and-set instruction or a database's conditional write does:`);
    m(LOCKS);
    m("invariant(Fix, ¬(p = crit ∧ q = crit))");
    md(r`The checker has tried all 3 reachable states. For a proof, lesson 2's induction: is "not both inside" inductive?`);
    m("inductive(Fix, ¬(p = crit ∧ q = crit))", { work: true });
    md(r`Not by itself: from an unreachable state where ‹q› is inside without the lock, ‹p› can enter. What rules it out is why the lock works: whoever is inside holds the lock. Strengthened with that, it is inductive:`);
    m("inductive(Fix, (p = crit → lock = true) ∧ (q = crit → lock = true) ∧ ¬(p = crit ∧ q = crit))");
    sec("Without an atomic step");
    md(r`Can two threads exclude each other with nothing but ordinary reads and writes? Give each a flag. Raising it first, then looking, closes the gap: a thread only looks once its own flag is up.`);
    m(FLAGS);
    m("invariant(Flags, ¬(p = crit ∧ q = crit))");
    m("deadlock(Flags)", { step: 0 });
    md(r`Safe, but both can raise their flags and then wait for each other for ever: a **deadlock**. The trace says what is missing: a tie-breaker for when both want in. Add a shared ‹turn›. After raising its flag, each thread gives the turn to the other, and enters once the other's flag is down or the turn has come back to it. Whoever wrote ‹turn› last waits. This is **Peterson's algorithm**:`);
    m(peterson("Peterson"));
    m("invariant(Peterson, ¬(p = crit ∧ q = crit))");
    m("deadlock(Peterson)");
    sec("In TLA+");
    md(`The atomic lock in TLA+, for the TLC model checker:

${FENCE}
VARIABLES p, q, lock
Init == p = "idle" /\\ q = "idle" /\\ lock = FALSE
PEnter == p = "idle" /\\ lock = FALSE /\\ p' = "crit" /\\ lock' = TRUE /\\ UNCHANGED q
PExit  == p = "crit" /\\ p' = "idle" /\\ lock' = FALSE /\\ UNCHANGED q
QEnter == q = "idle" /\\ lock = FALSE /\\ q' = "crit" /\\ lock' = TRUE /\\ UNCHANGED p
QExit  == q = "crit" /\\ q' = "idle" /\\ lock' = FALSE /\\ UNCHANGED p
Next == PEnter \\/ PExit \\/ QEnter \\/ QExit
MutualExclusion == ~(p = "crit" /\\ q = "crit")
${FENCE}

The primed variables are the next state's; ‹UNCHANGED› says what an action leaves alone, which a system cell leaves implicit.`);
    sec("In Lean");
    md(r`The atomic lock again, and lesson 2's induction with the strengthened invariant:`);
    lean(r`/-- Two processes and a lock: each is in its critical section or not. -/
structure Mutex where
  p : Bool
  q : Bool
  lock : Bool
  deriving DecidableEq, Repr

def mutex : TS Mutex where
  init s := s = ⟨false, false, false⟩
  step s t :=
    (s.p = false ∧ s.lock = false ∧ t = { s with p := true, lock := true }) ∨
    (s.p = true ∧ t = { s with p := false, lock := false }) ∨
    (s.q = false ∧ s.lock = false ∧ t = { s with q := true, lock := true }) ∨
    (s.q = true ∧ t = { s with q := false, lock := false })

/-- The strengthened invariant: whoever is inside holds the lock, and not both are inside. -/
def MutexInv (s : Mutex) : Prop :=
  (s.p = true → s.lock = true) ∧ (s.q = true → s.lock = true) ∧ ¬(s.p = true ∧ s.q = true)`);
    lx(`theorem mutexInv_init : MutexInv ⟨false, false, false⟩ := by`, r`Prove that the strengthened invariant holds initially.`, `  simp [MutexInv]`, [r`Unfold ‹MutexInv›: every part is about ‹false = true›.`]);
    lean(r`theorem mutex_safe : ∀ s, Reachable mutex s → ¬(s.p = true ∧ s.q = true) := by
  intro s h
  have : MutexInv s := by
    apply invariant_of_inductive mutex MutexInv _ _ s h
    · intro s hs; simp [mutex] at hs; subst hs; exact mutexInv_init
    · intro s t hI hst
      obtain ⟨hp, hq, hpq⟩ := hI
      rcases s with ⟨p, q, l⟩
      simp only [mutex] at hst
      rcases hst with ⟨h1, h2, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, rfl⟩ | ⟨h1, rfl⟩ <;>
        simp_all [MutexInv] <;> cases p <;> cases q <;> simp_all
  exact this.2.2`);
    sec("Exercises");
    md(r`Peterson's algorithm with its two writes the other way round: give away the turn first, then raise the flag.`);
    m(peterson("Swapped", "", true));
    ex("reach(Swapped, p = crit ∧ q = crit)", r`Can both threads be inside at once in ‹Swapped›? Answer ‹true› or ‹false›.`, [r`Let ‹p› give away the turn, then ‹q›: now the turn is ‹p›'s. Can ‹q› get in before ‹p›'s flag goes up?`], { hide: true });
    md(r`Strict alternation: one shared ‹turn›, and each thread hands it over on the way out.`);
    m(`let Turn = system(
  var p in {idle, crit}
  var q in {idle, crit}
  var turn in {P, Q}
  init p = idle ∧ q = idle ∧ turn = P
  action penter when p = idle ∧ turn = P do p := crit
  action pexit when p = crit do p := idle, turn := Q
  action qenter when q = idle ∧ turn = Q do q := crit
  action qexit when q = crit do q := idle, turn := P
)`);
    ex("invariant(Turn, ¬(p = crit ∧ q = crit))", r`Is ‹Turn› safe: never both inside?`, []);
    ex("deadlock(Turn)", r`Can ‹Turn› deadlock?`, []);
    md(r`
> [!summary]
> A lock that checks and then takes is a race, because the check and the take are separate steps; the checker finds the interleaving. One fix makes them one step, and an inductive invariant ("inside means holding the lock") proves it. Without an atomic step, flags alone deadlock, and Peterson's turn breaks the tie; the order of its two writes matters.
`);
    md(r`‹Turn› passes both checks, yet ‹p› cannot go in twice in a row: if ‹q› stops wanting in, ‹p› waits for ever. No state is bad; a good thing just never happens. Saying that needs a second kind of property, lesson 5's. Before that, the lock as programs keep it: one per key, in a table, with calls that each promise to be one step.`);
  });

  add("04-per-key-locks.chalk", "Linearizability and per-key locks", "One lock per key, made on demand: why a library call may be one step and two calls may not, the run in which two jobs hold two locks for one key, a fresh name as all a new lock is, and a fix proved by induction.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Linearizability and per-key locks");
    md(r`
> [!goal]
> Model a table with one lock per key, made on demand; say why each call on the table or on a lock is one step and the pair of them is not; find the run in which two jobs hold two different locks for one key; and fix it, with a proof.
`);
    md(r`A service runs jobs for many customers. Two jobs for the same customer must not overlap; jobs for different customers may. Lesson 3's lock, one for everything, would make every customer wait for every other. So keep a **table**: one lock per customer, made the first time a job for that customer arrives, and removed when the job is done, so that the table does not grow with every customer ever seen. A job for customer ‹key›:`);
    md(`${FENCE}
lock = table.getOrAdd(key, new Lock())    // the entry, made if there is none
lock.wait()                               // blocks until the lock is free
… the work for key …
lock.release()
table.remove(key)
${FENCE}

In .NET this is a ‹ConcurrentDictionary› of ‹SemaphoreSlim›s; in Go a ‹sync.Map› of mutexes. The shape is the same everywhere, and so is the bug.`);
    md(r`
> [!try]
> Each line is a call that the library promises is atomic. Is the sequence? Before reading on, find an order of two jobs' steps that puts both into the work at once.
`);
    sec("When is a call one step?");
    md(r`
> [!definition] Linearizability
> A call on a shared object is **linearizable** when it appears to take effect at one instant between its start and its return. An object is linearizable when every history of overlapping calls on it has the same effect as some sequence of those calls, one at a time, in an order that keeps each call before every call that started after it returned (Herlihy and Wing, 1990).
`);
    md(r`That is the licence for a model. A linearizable call is one action: its guard is when the instant can come (‹wait›'s instant comes when the lock is free), its updates are what the instant does. The real call runs many instructions, and the promise says that no one can tell. Lesson 3 used it without saying so: a compare-and-set is linearizable, and ‹Fix› made it one action. A table's ‹getOrAdd› and ‹remove›, a lock's ‹wait› and ‹release›: each comes with the promise.`);
    md(r`The promise ends at the call's return. Two calls in a row are two instants with a gap between them, and lesson 3's check-then-act lived in such a gap: two calls on the one lock. Here the calls are on two objects, the table and the lock, and the gap is between the table's answer and the lock's take.`);
    sec("A model");
    md(r`Two jobs, ‹p› and ‹q›, for one customer (jobs for different customers never meet at an entry, so one key is enough). Each job is ‹idle›, has ‹got› a lock from the table, or is inside (‹crit›). ‹lp› and ‹lq› name the lock each job got, 0 for none; ‹tab› names the lock the table's entry holds, 0 for no entry. A new lock is a name no one has: the lowest of 1 and 2 that the other job does not hold (‹pnew›, ‹pnew2›). A lock is held when a job is inside with it, so ‹wait› is enabled when the other job is not inside with the same name. The model makes ‹release› and ‹remove› one step, ‹done›: joining two calls can only hide interleavings, so a bug the joined model finds, the program has too.`);
    m(KEYED);
    md(r`‹p› makes the lock and goes in; ‹q› looks it up, waits for ‹p›, and goes in after. The lock did its job:`);
    m("trace(Keyed; pnew, qget, pwait, pdone, qwait, qdone)", { step: 0 });
    md(r`
> [!try]
> Now let ‹p› come back for another job for the same customer. Find a run in which both are inside.
`);
    m("invariant(Keyed, ¬(p = crit ∧ q = crit))", { step: 0 });
    md(r`‹p› makes lock 1 and goes in; ‹q› looks up lock 1 and waits on it. ‹p› finishes and removes the entry. ‹p›'s next job finds no entry, makes lock 2, and goes in. ‹q›'s wait on lock 1 succeeds: both inside. Each job holds a lock. They hold different locks. The table was there to give both jobs one name for "the lock for this key", and in the gap between ‹q›'s lookup and its take, that name went stale.`);
    md(r`What should have held, and does not:`);
    m("invariant(Keyed, (p = crit → lp = tab) ∧ (q = crit → lq = tab))", { step: 0 });
    md(r`Whoever is inside holds the lock the table names now. ‹q› is inside with lock 1 and the table names nothing: ‹p› removed the entry. From there, ‹p›'s next job makes lock 2. This is the property a per-key lock rests on: with it, two jobs inside hold the table's one name, and a lock has one holder.`);
    sec("Fresh names");
    md(r`‹new Lock()› gives a name no one else has, and that is all it gives: one lock is told from another only by being a different one. The model gives out 1 and 2 in turn, and two names are enough for two jobs, because a name nobody holds any more can be given out again: nothing can tell it from a new one. In the process calculi this is **restriction**, $\nu x$: a name known to no one else, with the rule that a name no one knows is as good as new. In those words, the bug is two jobs holding different names for what the table was to make one name, the lock for this key.`);
    sec("Checking after the take");
    md(r`The gap cannot be closed: the table and the lock are two objects, and no call takes from both at once. Lesson 3 closed its gap by making the check and the take one step. Here, keep the gap and check after the take instead: once a job holds its lock, it looks at the table again. If the entry still names its lock, it goes in; if not, someone removed the entry while it waited, so it releases and starts over. And on the way out it removes the entry first, then releases:`);
    md(`${FENCE}
loop:
  lock = table.getOrAdd(key, new Lock())
  lock.wait()
  if table.get(key) ≠ lock: lock.release(); continue
  … the work for key …
  table.remove(key)
  lock.release()
  break
${FENCE}

A job is ‹idle›, has ‹got› a lock, has taken it (‹took›), is inside (‹crit›), or is on the way ‹out› with the entry removed and the lock still held. A lock is held from the take to the release.`);
    m(checked("Checked"));
    m("invariant(Checked, ¬(p = crit ∧ q = crit))");
    md(r`For a proof, lesson 2's induction. "Inside means holding the table's lock" is not inductive by itself:`);
    m("inductive(Checked, (p = crit → lp = tab) ∧ (q = crit → lq = tab) ∧ ¬(p = crit ∧ q = crit))", { work: true });
    md(r`The counterexample starts from a state no run reaches: ‹q› inside with no lock at all (‹lq = 0›) and no entry in the table; then ‹p›'s new entry names a lock ‹q› does not hold. What rules such states out is why the check works: a job has a name exactly when it is not idle, and a lock has one holder, from the take to the release. With both, it is inductive:`);
    m("inductive(Checked, (p = crit → lp = tab) ∧ (q = crit → lq = tab) ∧ ¬((p = took ∨ p = crit ∨ p = out) ∧ (q = took ∨ q = crit ∨ q = out) ∧ lp = lq) ∧ (p = idle → lp = 0) ∧ (q = idle → lq = 0) ∧ (p ≠ idle → lp ≠ 0) ∧ (q ≠ idle → lq ≠ 0))");
    sec("In Lean");
    md(r`A fresh name, as a function: one more than the largest name in use. The lemma is the whole of what "fresh" means.`);
    lean(r`/-- A name no lock in use has: one more than the largest. -/
def freshName (used : List Nat) : Nat := used.foldr max 0 + 1

/-- Every name in use is at most the largest. -/
theorem le_foldr_max (used : List Nat) : ∀ x ∈ used, x ≤ used.foldr max 0 := by
  intro x hx
  induction used with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.foldr]
    rcases List.mem_cons.mp hx with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)`);
    lx(`theorem freshName_not_mem (used : List Nat) : freshName used ∉ used := by`, r`Prove that the fresh name is not in use.`, `  intro h
  have := le_foldr_max used _ h
  simp only [freshName] at this
  omega`, [
      r`Suppose it is in use (‹intro h›): then by ‹le_foldr_max› it is at most the largest name.`,
      r`Unfold ‹freshName› in that fact (‹simp only [freshName] at this›); ‹omega› finishes.`,
    ]);
    sec("Exercises");
    md(r`The same check, with the two calls on the way out the other way round: release, then remove.`);
    m(checked("Swapped", true));
    ex("invariant(Swapped, ¬(p = crit ∧ q = crit))", r`Is ‹Swapped› safe: never both inside? Answer ‹true› or ‹false›.`, [r`After ‹p› releases, ‹q› can take lock 1 and pass its check: the entry is still there.`, r`Then ‹p› removes the entry, and ‹p›'s next job makes lock 2.`], { hide: true });
    ex("reach(Keyed, p = crit ∧ tab = 0)", r`In ‹Keyed›, can a job be inside while the table has no entry for the key? Answer ‹true› or ‹false›.`, [r`Let ‹q› look up ‹p›'s lock, go in and finish before ‹p› takes it.`], { hide: true });
    md(r`A different fix counts the jobs using the entry. The lookup raises the count in the same step, and the last job out removes the entry. The table has to offer that: an update of the entry, lock and count together, as one call.`);
    m(COUNTED);
    ex("invariant(Counted, ¬(p = crit ∧ q = crit))", r`Is ‹Counted› safe: never both inside?`, []);
    ex("reach(Counted, tab = 2)", r`Does ‹Counted› ever make a second lock? Answer ‹true› or ‹false›.`, [r`The entry goes only when the count is 0, so no job holds the old name, and the lowest free name is 1 again.`], { hide: true });
    md(r`
> [!summary]
> A linearizable call takes effect at one instant, so a model may make it one action; the promise ends at the call's return. The gap between two calls, on the table and on the lock, is where a per-key lock fails: the entry is removed and made again between a lookup and a take, and two jobs hold two locks for one key. A new lock is only a fresh name. Checking the table again after the take, and removing before releasing, fixes it; an inductive invariant proves it.
`);
    md(r`‹Checked› never lets two in. But a job can take its lock, find the entry gone, and start over, and nothing says it will not find it gone every time, while the other job goes round and round. No state is bad; a good thing just never happens. Saying that needs a second kind of property, the next lesson's.`);
    md(r`
> [!note] A lock per key, held for one instant
> Google's Omega scheduler keeps a sequence number per machine and checks it only at the instant a scheduler commits, with no lock while it plans: a per-key lock held for one step, paid for in retries. [Scheduling without a lock](#course=crdt&lesson=12&app=1), an optional notebook in the CRDT course, models it with this course's tools.
`);
  });

  add("05-safety-liveness.chalk", "Safety and liveness", "Nothing bad happens; something good eventually does. Finite counterexamples and infinite ones, deadlocks and lassos, and the fairness a scheduler must promise.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Safety and liveness");
    md(r`
> [!goal]
> Tell "nothing bad happens" from "something good eventually happens" by the shape of their counterexamples, and see which promise from the scheduler makes "eventually" true.
`);
    md(r`A lock that never lets anyone in is perfectly safe: no state ever has both threads inside. Lesson 3's flags came close to that. So mutual exclusion is not all we want; we also want each thread that is waiting to get in, eventually.`);
    md(r`The two claims fail differently. "Never both inside" fails at a moment: show the trace up to the bad state, and it is refuted, whatever comes after. "Eventually gets in" fails at no moment: after any trace that can go on, the thread might still get in later. A counterexample has to be a whole run that never gets there: one that stops, or one that goes on for ever.`);
    md(r`
> [!definition] Safety and liveness
> A **safety** property says nothing bad ever happens; a finite trace refutes it (invariants are safety properties). A **liveness** property says something good eventually happens; no trace that can still go on refutes it, only a complete run that never gets there: one that stops in a **deadlock**, where no action is enabled, or, on a finite system, a **lasso**, a path into a loop that repeats for ever.
`);
    md(r`Lesson 3's flags gave a run of the first kind: both flags up, both threads waiting, no action enabled. Runs of the second kind need a closer look.`);
    sec("Runs that loop, and fairness");
    md(r`Here nothing stops. Thread ‹q› waits to enter; thread ‹p› has work of its own, and alternates between working and resting.`);
    m(`let Spin = system(
  var p in {idle, busy}
  var q in {wait, crit}
  init p = idle ∧ q = wait
  action pwork when p = idle do p := busy
  action prest when p = busy do p := idle
  action qenter when q = wait do q := crit
)`);
    md(r`
> [!try]
> Does ‹q› always get in eventually?
`);
    m("eventually(Spin, q = crit)", { step: 0 });
    md(r`No: the lasso runs ‹p› for ever and never ‹q›, though ‹qenter› is enabled all along. That is not a bug in the threads; it is a scheduler that never runs ‹q›. Liveness in a concurrent system rests on a promise from the scheduler: a **fairness** assumption. **Weak fairness** for an action: if it stays enabled, it is eventually taken. A system marks such an action ‹fair›:`);
    m(`let Spin2 = system(
  var p in {idle, busy}
  var q in {wait, crit}
  init p = idle ∧ q = wait
  action pwork when p = idle do p := busy
  action prest when p = busy do p := idle
  fair action qenter when q = wait do q := crit
)`);
    m("eventually(Spin2, q = crit)");
    md(r`Weak fairness is not always enough. Put the lock back: ‹p› takes and releases it over and over, and ‹q› needs it free.`);
    m(waiter("W", "fair "));
    m("eventually(W, q = crit)", { step: 0 });
    md(r`On this lasso ‹qenter› is enabled only while ‹p› is out, never continuously, so weak fairness owes ‹q› nothing. **Strong fairness**: if an action is enabled again and again, it is eventually taken.`);
    m(waiter("S", "strong fair "));
    m("eventually(S, q = crit)");
    md(r`Peterson's algorithm needs only the weak promise, for every step. If ‹p› comes round again while ‹q› waits, its next move hands ‹q› the turn; from then on ‹q›'s way in stays open, and ‹p›'s is shut, until ‹q› has been through.`);
    m(peterson("Peterson", "fair "));
    m("eventually(Peterson, q = crit)");
    sec("In Lean");
    md(r`Termination is liveness too: every run reaches a final state. Its proof is a measure, a natural number that every step lowers, because such a number cannot go down for ever.`);
    lx(`theorem no_infinite_descent (f : Nat → Nat) (h : ∀ n, f (n + 1) < f n) : False := by`, r`Prove that no sequence of natural numbers decreases forever.`, `  have key : ∀ n, f n + n ≤ f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => have := h k; omega
  have := key (f 0 + 1)
  omega`, [
      r`Show first that $f(n) + n \le f(0)$ for every $n$, by induction.`,
      r`Then take $n = f(0) + 1$: impossible.`,
    ]);
    sec("Exercises");
    md(r`Two workers each need two forks, and take them in opposite orders: ‹a› takes fork 1 first, ‹b› fork 2.`);
    m(`let Forks = system(
  var a in {idle, one, both}
  var b in {idle, one, both}
  var f1 in bool
  var f2 in bool
  init a = idle ∧ b = idle ∧ f1 = false ∧ f2 = false
  action a1 when a = idle ∧ f1 = false do a := one, f1 := true
  action a2 when a = one ∧ f2 = false do a := both, f2 := true
  action arel when a = both do a := idle, f1 := false, f2 := false
  action b1 when b = idle ∧ f2 = false do b := one, f2 := true
  action b2 when b = one ∧ f1 = false do b := both, f1 := true
  action brel when b = both do b := idle, f1 := false, f2 := false
)`);
    ex("deadlock(Forks)", r`Predict, then check: can ‹Forks› deadlock? Answer ‹true› or ‹false›.`, [r`Let each worker take its first fork.`, r`The usual cure is to take forks in one global order: with both taking fork 1 first, whoever holds it can always get fork 2.`], { hide: true });
    ex("eventually(Peterson, p = crit)", r`With every step weakly fair, does ‹p› always get into ‹Peterson›'s critical section eventually?`, [r`The algorithm is symmetric.`]);
    md(r`
> [!summary]
> Safety fails on a finite trace; liveness only on a complete run, one that stops (a deadlock) or one that loops (a lasso). Whether "eventually" holds depends on what the scheduler promises: weak fairness protects an action that stays enabled, strong fairness one that is enabled again and again.
`);
    md(r`Invariants, deadlocks, "eventually": three commands for three kinds of claim. The next lesson gives them one language, and one way to compute them all.`);
  });

  add("06-temporal-logic.chalk", "Temporal logic as fixed points", "Words for always and eventually, on some path and on every path; each one computed by repeating a step until nothing changes: least and greatest fixed points.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Temporal logic as fixed points");
    md(r`
> [!goal]
> Say "always", "eventually", "on some path" and "on every path" in one language, and compute each one by working backwards until nothing changes.
`);
    md(r`Two letters say where we look and two say when: **E**, on some path, and **A**, on every path; **F**, eventually (at some future state), and **G**, always (at every one); **X** is the next state. So $\mathsf{EF}\,\varphi$: some path reaches $\varphi$; $\mathsf{AG}\,\varphi$: $\varphi$ holds at every state of every path, an invariant; $\mathsf{AF}\,\varphi$: every path reaches $\varphi$; $\mathsf{EG}\,\varphi$: some path keeps $\varphi$ for ever. This is **CTL**.`);
    md(r`A system with two counters: ‹inc› counts ‹x› up to 3, and ‹move› moves one unit from ‹x› to ‹y›.`);
    m(COUNTER);
    md(r`
> [!try]
> How would you compute the set of states from which $y = 3$ can be reached? Start with the states where it holds.
`);
    md(r`Those states are in. So is every state with a step into them, and every state with a step into *those*, and so on, until a round adds nothing. Step through the rounds:`);
    m("ctl(C, EF y = 3)", { step: 0 });
    md(r`Each round applies one map to the set found so far: $Z \mapsto \varphi \cup \mathsf{EX}\,Z$, the goal together with the states that have a step into $Z$. The round that changes nothing has found a **fixed point**: $Z = \varphi \cup \mathsf{EX}\,Z$.`);
    sec("Why the least fixed point");
    md(r`That equation has more than one solution. Take three states: ‹a› steps to itself and to ‹b›, ‹b› steps back to ‹a›, and ‹c› has no steps in or out. Ask for $\mathsf{EF}\,c$: the map is $Z \mapsto \{c\} \cup \mathsf{EX}\,Z$, here on all eight sets of states.`);
    m("let P3 = subsets({a, b, c})");
    m("let f = map(P3; {}->{c}, {a}->{a,b,c}, {b}->{a,c}, {c}->{c}, {a,b}->{a,b,c}, {a,c}->{a,b,c}, {b,c}->{a,c}, {a,b,c}->{a,b,c})");
    m("fixpoints(P3, f)");
    md(r`$\{a, b, c\}$ is a fixed point too, and it claims that ‹a› can reach ‹c›, which is false. ‹a› and ‹b› hold each other up: each "can reach ‹c›" because the other can. The least solution holds only what is built up from the goal, one real step at a time, and Kleene iteration from $\varnothing$ finds it.`);
    m("lfp(P3, f)", { step: 0 });
    m("gfp(P3, f)");
    md(r`"Always" goes the other way. Start from the states where $\varphi$ holds, and remove those with a step out of the set, until nothing changes: the **greatest** fixed point of $Z \mapsto \varphi \cap \mathsf{AX}\,Z$. Staying for ever is assumed until a step refutes it. In ‹C›, $x + y \le 3$ holds in 10 states, and the set shrinks round by round to nothing:`);
    m("ctl(C, AG x + y ≤ 3)", { work: true });
    md(r`
> [!theorem] As fixed points
> On the lattice of sets of states, ordered by inclusion: $\mathsf{EF}\,\varphi$ is the least $Z$ with $Z = \varphi \cup \mathsf{EX}\,Z$, and $\mathsf{AG}\,\varphi$ the greatest $Z$ with $Z = \varphi \cap \mathsf{AX}\,Z$; likewise $\mathsf{AF}$ is a least fixed point and $\mathsf{EG}$ a greatest. The maps are monotone, so by Knaster–Tarski the fixed points exist, and on a finite lattice Kleene iteration reaches them: from $\varnothing$ for the least, from all states for the greatest.
`);
    m("ctl(C, AF y = 3)");
    md(r`This is *Order and lattices*' fixed-point lesson applied: the lattice is the powerset of the states, and the monotone map is a predicate transformer. Model checking a finite system is computing these fixed points.`);
    sec("In Lean");
    lean(r`/-- EX P: some step leads to a state where P holds. -/
def EX {σ : Type} (T : TS σ) (P : σ → Prop) (s : σ) : Prop := ∃ t, T.step s t ∧ P t

/-- The k-th approximation of EF P from below: P within k steps. -/
def EFk {σ : Type} (T : TS σ) (P : σ → Prop) : Nat → σ → Prop
  | 0 => fun s => P s
  | k + 1 => fun s => P s ∨ EX T (EFk T P k) s`);
    lx(`theorem EX_mono {σ : Type} (T : TS σ) (P Q : σ → Prop) (h : ∀ s, P s → Q s) :
    ∀ s, EX T P s → EX T Q s := by`, r`Prove that ‹EX› is monotone: the property the fixed-point argument needs.`, `  intro s ⟨t, hst, hp⟩
  exact ⟨t, hst, h t hp⟩`, [r`Take the witness step apart with ‹intro s ⟨t, hst, hp⟩›, and put it back with ‹h›.`]);
    lean(r`/-- The approximations only grow: the Kleene chain is increasing. -/
theorem EFk_mono {σ : Type} (T : TS σ) (P : σ → Prop) : ∀ k s, EFk T P k s → EFk T P (k + 1) s := by
  intro k
  induction k with
  | zero => intro s h; exact Or.inl h
  | succ k ih =>
    intro s h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (EX_mono T _ _ ih s h)`);
    sec("Exercises");
    ex("ctl(C, EF x = 3 ∧ y = 3)", r`Does $\mathsf{EF}(x = 3 \land y = 3)$ hold initially in ‹C›?`, []);
    ex("ctl(C, EG y < 3)", r`Does $\mathsf{EG}\,(y < 3)$ hold: is there a path that keeps $y < 3$ for ever?`, [r`"For ever" needs an infinite path. Does ‹C› have a cycle, and where does every path end?`]);
    ex("ctl(C, AF x = 3)", r`Does $\mathsf{AF}\,(x = 3)$ hold: does every path reach $x = 3$?`, [r`Can a path keep $x < 3$ all the way to its end?`]);
    md(r`
> [!summary]
> Temporal operators are fixed points of maps on sets of states: "eventually" a least one, built up from the goal, "always" a greatest one, whittled down from everything. Model checking a finite system is computing them by Kleene iteration.
`);
    md(r`All of this assumed one global state, and one step at a time. Machines that talk over a network share neither a state nor a clock. Which of their events came first? That is the next lesson.`);
  });

  add("07-happens-before.chalk", "Happens-before", "Without a shared clock, ask which event could have caused which: a partial order, a single counter that cannot capture it, and vector clocks that can.", ({ sec, md, m, ex, lean, lx, sc }) => {
    sec("Happens-before");
    md(r`
> [!goal]
> Order the events of machines that only talk by messages by what could have influenced what, and compute that order with vector clocks.
`);
    md(r`Machine ‹a› logs a debit at 10:00:02 by its clock; machine ‹b› logs a credit at 10:00:01 by its own. Which came first? Clocks drift, so the timestamps do not say. The question that matters is a different one: could the debit have caused the credit?`);
    sc(r`
clock t from 0 to 1
view 0, 5, -0.6, 1.6
noaxes
LA = segment(0.6 + i, 4.6 + i) faint
LB = segment(0.6, 4.6) faint
NA = label(0.3 + i, "a")
NB = label(0.3, "b")
A1 = point(1 + i) color 1
A2 = point(2.2 + i) color 1
A3 = point(4 + i) color 1
B1 = point(1.6) color 2
B2 = point(3.2) color 2
LA1 = label(A1, "a_1")
LA2 = label(A2, "a_2")
LA3 = label(A3, "a_3")
LB1 = label(B1, "b_1")
LB2 = label(B2, "b_2")
M1 = arrow(1 + i, 3.2) color 3
M2 = arrow(1.6, 4 + i) color 3
S = point(1 + i + t*(2.2 - i)) thick color 3
> show LA, LB, NA, NB | Two machines, $a$ and $b$; time runs to the right.
> show A1, A2, A3, LA1, LA2, LA3, B1, B2, LB1, LB2 | Their events, each machine's in its own order.
> show M1, M2 | Two messages: $a_1$ sends one that $b_2$ receives, and $b_1$ one that $a_3$ receives.
> show S; play t to 1 in 2s | Information moves only forward along a machine's line, or along a message. What $a_1$ knew can reach $b_2$: $a_1$ could have caused $b_2$.
> wait 1s | $a_2$ happens earlier than $b_2$, but no path leads from $a_2$ to $b_2$: nothing $a_2$ did can have reached $b_2$, and nothing of $b_2$ can have reached $a_2$.
`);
    md(r`
> [!definition] Happens-before (Lamport)
> Event $e$ **happens before** $f$ when $e$ comes earlier on the same machine, or $e$ sends a message that $f$ receives, or a chain of these leads from $e$ to $f$. Events neither of which happens before the other are **concurrent**. Happens-before is a partial order.
`);
    m("let E = events({a1, a2, a3}, {b1, b2}; a1->b2, b1->a3)");
    m("le(E, a1, b2)", { work: true });
    m("concurrent(E, a2, b2)");
    md(r`
> [!mistake]
> Messages cannot travel back in time: a pattern where an event would happen before itself is not a computation.
`);
    m("events({a1, a2}, {b1, b2}; a2->b1, b2->a1)");
    sec("Computing it locally");
    md(r`No machine sees the whole diagram. Can each event carry a tag, computed from what its machine has seen, such that comparing two tags says whether one event happens before the other?`);
    md(r`The first idea is one number per event, Lamport's clock: count up by one at each event, and on receiving a message, first catch up with the number it carries. If $e$ happens before $f$, $e$'s number is smaller. Here $a_1, a_2, a_3$ get $1, 2, 3$ and $b_1, b_2$ get $1, 2$. But the converse fails: $b_1$'s 1 is below $a_2$'s 2, and yet`);
    m("le(E, b1, a2)");
    md(r`One number cannot record *whose* events it has heard of. So keep a number per machine: for each machine, how many of its events this event has heard of.`);
    md(r`
> [!definition] Vector clock
> Each event gets a vector with an entry per machine: how many of that machine's events happen before it or are it. For two different events, $e$ happens before $f$ exactly when $e$'s vector is $\le$ $f$'s in every entry.
`);
    m("clocks({a1, a2, a3}, {b1, b2}; a1->b2, b1->a3)");
    md(r`$a_2 = (2, 0)$ and $b_2 = (1, 2)$: neither is below the other, so they are concurrent. A machine computes its clocks with no global clock: count its own entry up at each event, attach the vector to every message, and on receipt take the entrywise maximum with the message's.`);
    sec("In Lean");
    lean(r`/-- A vector clock, one entry per process. -/
abbrev VC := List Nat

def VC.le (a b : VC) : Prop := a.length = b.length ∧ ∀ i (h₁ : i < a.length) (h₂ : i < b.length), a[i] ≤ b[i]

def VC.merge (a b : VC) : VC := List.zipWith max a b

#eval VC.merge [2, 0, 1] [1, 3, 1]`);
    lx(`theorem VC.le_merge_left (a b : VC) (h : a.length = b.length) : VC.le a (VC.merge a b) := by`, r`Prove that merging clocks on receipt never goes back: the receiver's old clock is below the merge.`, `  refine ⟨by simp [VC.merge, h], ?_⟩
  intro i h₁ h₂
  simp [VC.merge]
  omega`, [r`Two parts: the lengths agree, and each entry is below.`, r`‹simp [VC.merge]› turns an entry of the merge into a ‹max›; ‹omega› finishes.`]);
    sec("Exercises");
    ex("concurrent(E, a1, b1)", r`Are ‹a1› and ‹b1› concurrent?`, []);
    ex("le(E, b1, a3)", r`Does ‹b1› happen before ‹a3›?`, []);
    ex("le(E, a2, b2)", r`$a_2$'s vector is $(2, 0)$ and $b_2$'s is $(1, 2)$. Does ‹a2› happen before ‹b2›?`, [r`Compare the vectors entry by entry.`]);
    md(r`
> [!summary]
> Without a shared clock, "earlier" is the wrong question; "could have influenced" is the right one, and it is a partial order. A single counter respects it but cannot detect concurrency; a vector of counters, one per machine, computes it exactly and locally.
`);
    md(r`Messages carry the influence. Networks lose messages, so senders send again, and then a message can arrive twice. What does that do to the receiver? That is the next lesson.`);
  });

  add("08-effectively-once.chalk", "Effectively-once delivery", "A client that retries because it cannot tell a lost request from a lost reply; the duplicate that follows; and the idempotent handler that makes the effect happen once.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Effectively-once delivery");
    md(r`
> [!goal]
> See why retrying a request applies it twice, and make the effect happen once anyway.
`);
    md(r`A client asks a server to add 5 to a balance, and hears nothing back. Either the request was lost, and the server did nothing, or the reply was lost, and the server has already added 5. The client cannot tell which. Sending again is the only way to be sure the request gets through.`);
    md(r`A model: the client tries at most twice; the network may lose the request or the reply; the server adds one to ‹applied› for each request it receives.`);
    m(client("Retry", false));
    md(r`
> [!try]
> Can the request be applied twice? Does a message have to be lost for that?
`);
    m("invariant(Retry, applied ≤ 1)", { step: 0 });
    md(r`No message was lost. The server applied the request, and while the reply was still on its way the client stopped waiting and sent again; the server applied that too. A lost reply does the same, one step later. Retries turn "at most once" into **at least once**: the client can make sure a request is applied, but not that it is applied only once. **Exactly-once delivery** is not something a network can promise.`);
    sec("Making a duplicate harmless");
    md(r`What can be promised is an effect that happens once. Make applying a request twice the same as applying it once: the handler is **idempotent**. Here the server remembers that it has applied the request (in practice, its id), and answers a repeat without applying it:`);
    m(client("Dedup", true));
    m("invariant(Dedup, applied ≤ 1)");
    md(r`The same invariant, now true. **Effectively once** is at-least-once delivery plus an idempotent handler. Idempotence is a property of the handler, not of the network, so it can be proved once, about the handler alone.`);
    md(r`With a cap of two tries, both can be lost, and the client gives up:`);
    m("reach(Dedup, tries = 2 ∧ req = false ∧ reply = none ∧ applied = 0)", { step: 0 });
    md(r`Without the cap the client retries for ever, and whether it eventually gets a reply is a liveness question. It holds when the network promises that a message sent again and again is eventually delivered: strong fairness, from lesson 5, on the steps that deliver.`);
    m(`let Forever = system(
  var req in bool
  var applied in 0..2
  var seen in bool
  var reply in {none, flying, got}
  init req = false ∧ applied = 0 ∧ seen = false ∧ reply = none
  action send when req = false ∧ reply ≠ got do req := true
  action lose when req = true do req := false
  strong fair action deliver when req = true ∧ seen = false do req := false, applied := applied + 1, seen := true, reply := flying
  strong fair action again when req = true ∧ seen = true do req := false, reply := flying
  action loseReply when reply = flying do reply := none
  strong fair action gotReply when reply = flying do reply := got
)`);
    m("eventually(Forever, reply = got)");
    sec("In Lean");
    lean(r`/-- A handler that adds to a balance: a duplicate is applied twice. -/
def credit (balance : Nat) (amount : Nat) : Nat := balance + amount

example : credit (credit 0 5) 5 ≠ credit 0 5 := by decide

/-- A handler that records a message id in a set. -/
def record (seen : List Nat) (m : Nat) : List Nat := if m ∈ seen then seen else m :: seen`);
    lx(`theorem record_idempotent (seen : List Nat) (m : Nat) : record (record seen m) m = record seen m := by`, r`Prove that recording a message twice is recording it once.`, `  unfold record
  by_cases h : m ∈ seen <;> simp [h]`, [r`Unfold ‹record› and split on whether ‹m› was already seen.`]);
    sec("Exercises");
    md(r`Some requests are idempotent without any memory. "Set ‹x› to 1" in place of "add 1 to ‹x›":`);
    m(`let Put = system(
  var tries in 0..2
  var req in bool
  var x in 0..2
  var reply in {none, flying, got}
  init tries = 0 ∧ req = false ∧ x = 0 ∧ reply = none
  action send when tries < 2 ∧ req = false ∧ reply ≠ got do tries := tries + 1, req := true
  action lose when req = true do req := false
  action deliver when req = true do req := false, x := 1, reply := flying
  action loseReply when reply = flying do reply := none
  action gotReply when reply = flying do reply := got
)`);
    ex("invariant(Put, x ≤ 1)", r`Retries and all, does $x \le 1$ hold in every reachable state of ‹Put›? Answer ‹true› or ‹false›.`, [r`Applying ‹x := 1› twice leaves ‹x = 1›.`], { hide: true });
    ex("invariant(Retry, applied ≤ 1)", r`Does the counting handler, ‹Retry›, apply the request at most once?`, []);
    md(r`
> [!summary]
> A client that hears nothing cannot tell a lost request from a lost reply, so it retries, and retries duplicate. Effectively-once processing is at-least-once delivery plus an idempotent handler, and idempotence is a one-line theorem about the handler, not a property of the network.
`);
    md(r`‹Dedup› keeps "applied at most once" through every loss and retry. Is that all it does, or does it behave, step by step, like a server that applies each request exactly when asked? The next lesson makes "behaves like" precise.`);
  });

  add("09-refinement.chalk", "Refinement", "An implementation's steps are the specification's steps or invisible ones: checking that one system implements another, and an operation-rewriting optimization proved sound.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Refinement");
    md(r`
> [!goal]
> Check that a detailed system does only what an abstract one allows, by mapping its states and matching its steps.
`);
    md(r`A specification of lesson 8's server says only this: the request goes from not applied to applied, once. (‹applied› has room for a 2 that the specification never reaches, so that an implementation that goes there can be compared with it.)`);
    m("let Once = system(var applied in 0..2; init applied = 0; action apply when applied = 0 do applied := 1)");
    m(client("Dedup", true));
    md(r`
> [!try]
> ‹Dedup› has six actions and ‹Once› one. In what sense could ‹Dedup› behave like ‹Once›?
`);
    md(r`Look at ‹Dedup› only through ‹applied›. ‹deliver› takes it from 0 to 1, a step of ‹Once›. Every other action (sending, losing, replying) leaves it alone: through this window, nothing happens. Such a step is a **stutter**, and allowing it is what lets an implementation have moving parts the specification never mentions.`);
    m("refines(Dedup, Once; applied := applied)");
    m(client("Retry", false));
    m("refines(Retry, Once; applied := applied)", { step: 0 });
    md(r`‹Retry›'s second delivery takes ‹applied› from 1 to 2: through the window, it does something ‹Once› never does.`);
    md(r`
> [!definition] Refinement
> A concrete system $C$ **refines** an abstract system $A$ under a mapping from $C$'s states to $A$'s when every initial state maps to an initial state, and every step of $C$ maps to a step of $A$ or to no change at all (a stutter). Then every behaviour of $C$, seen through the mapping, is a behaviour of $A$, so every safety property proved of $A$ holds of $C$ seen the same way.
`);
    md(r`The mapping can combine variables. Two counters, seen through their sum:`);
    m(TWO);
    m(SUM);
    m("refines(Two, Sum; s := a + b)", { work: true });
    md(r`An implementation that bumps both at once takes a step the specification does not have:`);
    m("let Jump = system(var a in 0..2; var b in 0..2; init a = 0 ∧ b = 0; action both when a < 2 ∧ b < 2 do a := a + 1, b := b + 1)");
    m("refines(Jump, Sum; s := a + b)", { step: 0 });
    sec("Normalizing operations, soundly");
    md(r`A client queues operations on a key (create, update, delete) and sends them in a batch. An optimizer folds adjacent operations into one: $\mathsf{update}\,a;\ \mathsf{update}\,b$ becomes $\mathsf{update}\,b$. The batch must still do the same to the store: the same idea as refinement, for a rewriting. Every fold must leave the store's final state the same, from every starting state.`);
    lean(r`/-- An operation on one key of a store: create (overwriting), update (only if present), delete. -/
inductive Op where
  | create (v : Nat)
  | update (v : Nat)
  | delete
  deriving DecidableEq, Repr

def Op.apply : Option Nat → Op → Option Nat
  | _, .create v => some v
  | some _, .update v => some v
  | none, .update _ => none
  | _, .delete => none

def run (s : Option Nat) (ops : List Op) : Option Nat := ops.foldl Op.apply s

/-- Two operations as one, when one does the work of both. -/
def combine : Op → Op → Option Op
  | .create _, .update b => some (.create b)
  | .update _, .update b => some (.update b)
  | _, .create b => some (.create b)
  | _, .delete => some .delete
  | _, _ => none`);
    lx(`theorem combine_sound (a b c : Op) (h : combine a b = some c) (s : Option Nat) :
    Op.apply (Op.apply s a) b = Op.apply s c := by`, r`Prove each combination sound: applying the two is applying the one, from any state.`, `  cases a <;> cases b <;> simp [combine] at h <;> subst h <;> cases s <;> rfl`, [r`Case on both operations; the impossible combinations fall away with ‹simp [combine] at h›.`, r`What is left: substitute ‹c› and try both starting states.`]);
    md(r`One fold at a time is sound; so is folding a whole batch, by induction on it:`);
    lean(r`/-- Normalize a batch: fold each operation into the next one where they combine. -/
def normalize : List Op → List Op
  | [] => []
  | a :: rest =>
    match normalize rest with
    | b :: tl => match combine a b with
      | some c => c :: tl
      | none => a :: b :: tl
    | [] => [a]

theorem normalize_sound : ∀ (ops : List Op) (s : Option Nat), run s (normalize ops) = run s ops := by
  intro ops
  induction ops with
  | nil => intro s; rfl
  | cons a rest ih =>
    intro s
    simp only [normalize, run, List.foldl_cons]
    split
    · rename_i b tl heq
      split
      · rename_i c hc
        have := ih (Op.apply s a)
        rw [heq] at this
        simp only [run, List.foldl_cons] at this ⊢
        rw [← this, ← combine_sound a b c hc s]
      · have := ih (Op.apply s a)
        rw [heq] at this
        simp only [run, List.foldl_cons] at this ⊢
        exact this
    · rename_i heq
      have := ih (Op.apply s a)
      rw [heq] at this
      simp only [run, List.foldl_cons, List.foldl_nil] at this ⊢
      exact this

#eval normalize [.create 1, .update 2, .update 3, .delete, .create 4]`);
    md(r`
> [!mistake]
> "Create then delete cancels out" looks like a fine fold, and it is wrong: if the key already existed, the pair deletes it, and the empty batch would not. Lean finds the starting state:
`);
    lean(r`example : run (some 7) [.create 1, .delete] ≠ run (some 7) [] := by decide`);
    sec("Exercises");
    ex("refines(Two, Sum; s := a)", r`Look at ‹Two› through ‹a› alone: ‹s := a›. Does it still refine ‹Sum›?`, [r`What does ‹tb› look like through ‹a›?`]);
    ex("refines(Jump, Sum; s := a + b)", r`Does ‹Jump› refine ‹Sum› under the sum mapping?`, []);
    md(r`
> [!summary]
> Refinement checks that an implementation only does what the specification allows, with its internal steps as stutters. A rewriting of operations is sound in the same sense: same effect from every state, which a structural induction proves once for every batch.
`);
    md(r`‹normalize› folds a batch in one fixed order, from the right. An optimizer that may fold anywhere, in any order: does it always stop, and does the order change the answer? That is the next lesson.`);
  });

  add("10-rewriting.chalk", "Rewriting systems", "Lesson 9's folds as rules on terms: rewriting to a normal form, termination by a measure, and confluence by critical pairs.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Rewriting systems");
    md(r`
> [!goal]
> Write an optimization as rewrite rules, show that rewriting always stops, and check that the order the rules fire in cannot change the answer.
`);
    md(r`Lesson 9's ‹normalize› folded a batch from the right. Written as rules instead, a fold may fire anywhere in the batch, in any order. That is more freedom, and two questions: does it always stop, and does every order give the same batch?`);
    md(r`
> [!definition] Term, rule, normal form
> A **term** is a variable or a symbol applied to terms: ‹then(create(1), done)›. A **rule** $l \to r$ rewrites any instance of $l$, anywhere in a term, to the same instance of $r$. A **normal form** is a term no rule applies to.
`);
    md(r`A batch is a term: ‹then(op, rest)› puts an operation before the rest, and ‹done› is the empty batch. The combinations are four rules. The variables are ‹u›, ‹v›, ‹w›, ‹x›, ‹y› and ‹z›; anything else is a symbol or a constant.`);
    m("let N = rules(\n  cu: then(create(x), then(update(y), z)) -> then(create(y), z)\n  uu: then(update(x), then(update(y), z)) -> then(update(y), z)\n  xc: then(u, then(create(y), z)) -> then(create(y), z)\n  xd: then(u, then(delete, z)) -> then(delete, z)\n)");
    m("rewrite(N, then(create(1), then(update(2), then(update(3), then(delete, then(create(4), done))))))", { step: 0 });
    md(r`Each step names its rule and marks where it applied: the leftmost-outermost redex, the first instance of a left side from the root. The answer is the batch ‹normalize› gave in lesson 9, ‹[create 4]›.`);
    sec("Termination");
    md(r`
> [!try]
> Why must rewriting with ‹N› stop, whatever the term and whatever order the rules fire in?
`);
    md(r`Every rule drops an operation, so the size (the number of symbols) goes down at each step, and a natural number cannot go down for ever: lesson 5's measure.`);
    m("terminates(N)", { work: true });
    md(r`Size is not always the right measure. Addition on numerals ‹0›, ‹s(0)›, ‹s(s(0))›, …:`);
    m("let A = rules(add(0, y) -> y; add(s(x), y) -> s(add(x, y)))");
    m("terminates(A)", { work: true });
    md(r`The second rule keeps the size: it only moves an ‹s› outward. What does go down is how much work is left inside ‹add›. Weigh ‹add›'s first argument double, an **interpretation** of the symbols as functions on numbers, and every step lowers it:`);
    m("terminates(A; add(x, y) = 2x + y, s(x) = x + 1)", { work: true });
    md(r`
> [!theorem] The check is sound
> With coefficients of at least one, a rule whose left side has a larger constant and no smaller coefficient is worth more for every value of the variables, and so is every term around an instance of it. Every step lowers a natural number, so no term rewrites for ever. The engine's ‹RewritingProofs› proves this, and the converse for a single rule: one that fails is worth no more on the right for some values.
`);
    sec("Confluence and critical pairs");
    md(r`
> [!definition] Confluent
> A system is **confluent** when any two ways of rewriting a term can be brought back together. A terminating, confluent system gives every term exactly one normal form: the optimizer's answer does not depend on which rule it tries first.
`);
    md(r`Two rules can only disagree where their left sides overlap. Each overlap gives a **critical pair**: the two results. If every pair rewrites to a common term (it is **joinable**), the system is locally confluent, and with termination, confluent (Newman's lemma). So finitely many overlaps decide a question about every term.`);
    m("critical(N)", { work: true });
    md(r`
> [!mistake]
> Add lesson 9's tempting fold, "create then delete cancels out":
`);
    m("let M = rules(\n  cu: then(create(x), then(update(y), z)) -> then(create(y), z)\n  uu: then(update(x), then(update(y), z)) -> then(update(y), z)\n  xc: then(u, then(create(y), z)) -> then(create(y), z)\n  xd: then(u, then(delete, z)) -> then(delete, z)\n  cd: then(create(x), then(delete, z)) -> z\n)");
    m("critical(M)", { work: true });
    md(r`The pair $(\mathsf{then}(\mathsf{delete}, z),\ z)$ does not join: the same batch normalizes to "delete" or to nothing depending on which rule fires first. Lesson 9's Lean found the store state where the two differ (the key already existed). Here the rules themselves show that something is wrong, before any semantics.`);
    sec("Normalization never lengthens a batch");
    md(r`Back in Lean, with lesson 9's ‹normalize›: it never makes a batch longer. (Its termination Lean checks by itself: the recursion is structural.)`);
    lx(`theorem normalize_length : ∀ ops : List Op, (normalize ops).length ≤ ops.length := by`, r`Prove it by induction on the batch.`, `  intro ops
  induction ops with
  | nil => simp [normalize]
  | cons a rest ih =>
    simp only [normalize]
    split
    · rename_i b tl heq
      rw [heq] at ih
      split <;> simp at ih ⊢ <;> omega
    · simp`, [r`‹induction ops›, then ‹simp only [normalize]› and ‹split› on what ‹normalize rest› gave.`, r`In the case ‹b :: tl›, rewrite ‹ih› with the equation ‹split› names, then ‹split› again on ‹combine a b›; ‹omega› finishes the arithmetic.`]);
    sec("Exercises");
    ex("rewrite(N, then(update(1), then(update(2), then(update(3), done))))", r`Normalize ‹then(update(1), then(update(2), then(update(3), done)))› with ‹N›. Write the term.`, [r`‹uu› keeps the second update.`]);
    ex("rewrite(N, then(create(1), then(delete, then(update(2), done))))", r`And ‹then(create(1), then(delete, then(update(2), done)))›?`, [r`No rule folds an update into a delete before it: an update on a missing key does nothing, but the rules keep it.`]);
    ex("terminates(A; add(x, y) = x + y + 1, s(x) = x + 1)", r`Would a plainer weight do: does ‹A› pass with ‹add(x, y) = x + y + 1› and ‹s(x) = x + 1›? Answer ‹true› or ‹false›.`, [r`Work out both sides of the second rule: ‹add(s(x), y)› and ‹s(add(x, y))›.`], { hide: true });
    ex("rewrite(A, add(s(s(0)), s(s(0))))", r`What is ‹add(s(s(0)), s(s(0)))›, rewritten with ‹A›?`, []);
    md(r`
> [!note] See also
> [The client–server protocol](#course=collab&lesson=1), in the course on collaborative editing, closes a whole grid of diamonds with no termination argument: there each diamond is closed by the transform itself, so closing one opens no new fork.
`);
    md(r`
> [!summary]
> Rewrite rules are an optimization written as equations directed left to right. A measure every rule lowers shows termination; joinable critical pairs show local confluence; together they give each term one normal form. A pair that does not join points at a rule to fix, or one to add (Knuth–Bendix completion).
`);
    md(r`A measure says a loop of rewriting stops. Lesson 8's retry loop stops for a blunter reason: a cap on the tries. What does the cap cost, in failures and in load? The last lesson counts.`);
  });

  add("11-retries.chalk", "Retries and backoff", "Retrying a call that fails at random: the chance that every attempt fails, the expected number of attempts, and the load and wait that backoff trades.", ({ sec, md, m, ex }) => {
    sec("Retries and backoff");
    md(r`
> [!goal]
> Work out how often a capped retry loop gives up, how many calls it makes on average, and how long backoff makes it wait.
`);
    md(r`Lesson 8's client tried twice and could still give up. More tries make giving up rarer, and cost calls. How much rarer, and how many calls?`);
    md(r`Say each attempt fails with probability $q$, independently of the others, and the client tries at most $n$ times. Take $q = 1/10$:`);
    m("let q = 1/10");
    md(r`
> [!try]
> What is the chance that three attempts all fail? That five do not all fail?
`);
    md(r`Independent failures multiply: all $n$ fail with probability $q^n$.`);
    m("q^3");
    m("1 - q^5");
    md(r`The same number comes from the other side. The first success is at attempt $k$ with probability $q^{k-1}(1 - q)$: $k - 1$ failures, then a success. Adding these up for $k = 1, \dots, 5$ gives the chance of some success:`);
    m("sum((1 - q)*q^(k - 1), k, 1, 5)", { work: true });
    md(r`That they agree is the geometric sum. With a symbol for $q$, multiplying by $1 - r$ telescopes:`);
    m("expand((1 - r)*sum(r^k, k, 0, 4))", { work: true });
    sec("Expected attempts");
    md(r`
> [!definition] Expected value
> The **expected** number of attempts is the sum of each count times its probability: $k$ attempts when the first success is at $k < n$, and $n$ when the first $n - 1$ fail.
`);
    m("sum(k*(1 - q)*q^(k - 1), k, 1, 4) + 5*q^4", { work: true });
    md(r`
> [!try]
> There is a shorter way. When does the client make an attempt $k + 1$ at all?
`);
    md(r`Exactly when the first $k$ attempts failed, which has probability $q^k$. Each attempt counts one when it happens, so the expected count is the sum of those chances:`);
    m("sum(q^k, k, 0, 4)");
    md(r`
> [!mistake]
> Retries look free when failures are rare: $1.1111$ calls per request. But failures are rarely independent. When a server is overloaded most calls fail, and the retries are more load on the server that is already failing:
`);
    m("sum((9/10)^k, k, 0, 4)");
    md(r`At $q = 9/10$ every request costs about four calls ($4.0951$): retries multiply the load just when the server can take the least. Hence retry budgets, which cap retries at a fraction of the traffic, and backoff.`);
    md(r`The expected attempts as a function of the failure rate:`);
    m("manipulate(sum(p^k, k, 0, 4), p, 0, 1)");
    sec("Exponential backoff");
    md(r`
> [!definition] Exponential backoff
> Wait $d$ before the second attempt, $2d$ before the third, $4d$ before the fourth: the wait before attempt $k + 2$ is $2^k d$. Real clients also cap it and add **jitter**, a random part, so that clients that failed together do not retry together.
`);
    md(r`With $d = 100$ ms and five attempts, the longest the client waits in all:`);
    m("sum(100*2^k, k, 0, 3)");
    md(r`On average far less: the wait before attempt $k + 2$ only happens when the first $k + 1$ attempts failed.`);
    m("sum(100*2^k*q^(k + 1), k, 0, 3)", { work: true });
    md(r`
> [!note]
> Retries repeat requests. A request that the server applied but whose reply was lost is sent again: lesson 8's idempotent handler is what makes retrying safe.
`);
    sec("Exercises");
    ex("(1/5)^3", r`A call fails with probability $1/5$. What is the chance that three attempts all fail?`, [r`Independent attempts: multiply.`]);
    ex("1 - (1/2)^4", r`With $q = 1/2$ and four attempts, what is the chance that the call succeeds?`, [r`One minus the chance that all four fail.`]);
    ex("sum((1/2)^k, k, 0, 3)", r`With $q = 1/2$ and at most four attempts, how many attempts does a request cost on average?`, [r`Sum $q^k$ for $k$ from $0$ to $n - 1$.`]);
    ex("sum(50*2^k, k, 0, 4)", r`Backoff starts at $50$ ms and doubles, with six attempts. How long does the client wait in all, at most?`, [r`Five waits: $50, 100, 200, 400, 800$.`]);
    md(r`
> [!summary]
> Independent attempts multiply: all $n$ fail with probability $q^n$, and the expected attempts are $\sum_{k<n} q^k$. Under overload $q$ is near one and retries multiply the load; backoff spaces them out, and costs little on average when failures are rare. Retrying is only safe with an idempotent handler.
`);
  });
}, { leanPrelude: true });

// ---------------------------------------------------------------------------------------------------
// Course 4. Collaborative editing with a central server: crdt's Collaborative text (TP1, the TP2 false
// tie, Jupiter named) built out into a client–server system. No Lean prelude: each lesson's Lean is in a
// namespace of its own and stands alone, so the edits and the transform are written out again where a
// lesson needs them (COLLAB_CORE), in the same words each time.
/** The course's edits on text and its transform: insert and delete by position, recursive on the list so
 *  that the proofs are inductions, and TP1's tie-break by site. */
const COLLAB_CORE = r`/-- Insert ‹x› at position ‹p› (at the end, if ‹p› is past it). -/
def insAt : Nat → Char → List Char → List Char
  | 0, x, s => x :: s
  | _ + 1, x, [] => [x]
  | p + 1, x, y :: s => y :: insAt p x s

/-- Delete the character at position ‹p› (nothing, if there is none). -/
def delAt : Nat → List Char → List Char
  | _, [] => []
  | 0, _ :: s => s
  | p + 1, y :: s => y :: delAt p s

/-- An edit: insert a character at a place (typed at a site, for ties), delete one, or nothing. -/
inductive Op where
  | ins (p : Nat) (x : Char) (site : Nat)
  | del (p : Nat)
  | nop
  deriving Repr, DecidableEq

def Op.apply : Op → List Char → List Char
  | .ins p x _, s => insAt p x s
  | .del p, s => delAt p s
  | .nop, s => s

/-- ‹T a b›: ‹a›, rewritten to apply after a concurrent ‹b›. Of two inserts at one place, the lower site goes first. -/
def T : Op → Op → Op
  | .ins p x i, .ins q _ j => if q < p ∨ (q = p ∧ j < i) then .ins (p + 1) x i else .ins p x i
  | .ins p x i, .del q => if q < p then .ins (p - 1) x i else .ins p x i
  | .del p, .ins q _ _ => if q ≤ p then .del (p + 1) else .del p
  | .del p, .del q => if q < p then .del (p - 1) else if q = p then .nop else .del p
  | a, .nop => a
  | .nop, _ => .nop

/-- Apply edits in order to a text, and read the result. -/
def run (os : List Op) (t : String) : String := String.ofList (os.foldl (fun s o => o.apply s) t.toList)`;
/** A lesson's own copy of the course's edits and transform, in its namespace. */
const collabCore = (ns, more = "") => `namespace ${ns}

${COLLAB_CORE}${more ? `\n\n${more}` : ""}

end ${ns}`.replace(/‹|›/g, "`");

course("collab", "Collaborative editing with a server",
  "From two sites to a working system: a client–server protocol in which TP1 is enough, optimistic concurrency on a versioned record, edits that compose, cursors and comments that move with the text, content that is never silently lost, the log as state and audit, lossless round trips, and a reference transform proved in Lean against which shipped code is tested.",
  "Distributed systems", (add, app) => {

  add("01-protocol.chalk", "The client–server protocol", "Jupiter in full: a client's in-flight batch and pending queue, versions and acknowledgements, broadcasts applied in version order, and the rebase of one sequence over another as a grid of TP1 squares, proved without a termination argument.", ({ sec, md, m, ex, lean, lx }) => {
    sec("The client–server protocol");
    md(r`
> [!goal]
> Build the protocol a client and a central server run so that every client ends with the same text using only TP1: what each side keeps, how versions acknowledge edits, why a broadcast that arrives early waits, and the theorem that lets a client rebase a whole sequence of edits.
`);
    md(r`This course starts where [Collaborative text](#course=crdt&lesson=10&app=1) stops. There, TP1 made two sites agree, three sites needed TP2, and a transform that satisfies TP1 failed it; a server that puts every edit in one order was named as the way out, and not built. Here it is built. The course also uses the systems course's state machines ([Mutual exclusion](#course=systems&lesson=3)) and compares one proof with its [Rewriting systems](#course=systems&lesson=10). Each lesson's Lean is in a namespace of its own and uses nothing from other lessons or courses.`);
    sec("Who keeps what");
    md(r`
> [!definition] The protocol
> **The server** keeps the document as a **log** of edits: the edit at position $v$ of the log makes **version** $v$. A client sends a **batch** of edits with the version it was typed against, its **base**. The server rewrites the batch past the log's edits after the base, appends it, and so gives its edits the next versions. It answers the author with an **acknowledgement** naming the batch's last version, and sends every other client the rewritten edits, each with its version.
>
> **A client** applies its own edits at once. It keeps the batch it has sent and not seen acknowledged, the **in-flight** batch (one at a time), and the edits typed since, the **pending** queue, which it sends as the next batch once the acknowledgement comes. An edit from the server with version $v$ is applied only after version $v - 1$; one that arrives early is held back. Before applying it, the client rewrites it past its in-flight and pending edits, and rewrites those past it.
`);
    md(r`The two-party core, a client and a server each rewriting the other's edits past its own unacknowledged ones, is the Jupiter system's (Nichols, Curtis, Dixon and Lamping, 1995). One batch in flight at a time is a way of building the client that keeps the server's side simple: a batch is always typed against a version the server has.`);
    sec("Versions, in order");
    md(r`Two broadcasts, versions 2 and 3, are on their way to a client that has applied version 1. A network may deliver them in either order. A client that applies whatever arrives:`);
    m(`let Eager = system(
  var w2 in {sent, here, used}
  var w3 in {sent, here, used}
  init w2 = sent ∧ w3 = sent
  action arrive2 when w2 = sent do w2 := here
  action arrive3 when w3 = sent do w3 := here
  action use2 when w2 = here do w2 := used
  action use3 when w3 = here do w3 := used
)`);
    md(r`
> [!try]
> Version 3 was rewritten by the server for a text that already has version 2 in it. What goes wrong if the client applies it first?
`);
    m("invariant(Eager, w3 = used → w2 = used)", { step: 0 });
    md(r`Version 3's positions count characters that version 2 put there, or no longer count ones it removed; applied first, it lands in the wrong place. The fix is a guard: version 3 waits until version 2 is used.`);
    m(`let Hold = system(
  var w2 in {sent, here, used}
  var w3 in {sent, here, used}
  init w2 = sent ∧ w3 = sent
  action arrive2 when w2 = sent do w2 := here
  action arrive3 when w3 = sent do w3 := here
  action use2 when w2 = here do w2 := used
  action use3 when w3 = here ∧ w2 = used do w3 := used
)`);
    m("invariant(Hold, w3 = used → w2 = used)");
    md(r`Versions do the work that causal delivery did for the op-based CRDTs: a client applies the server's edits in the server's order, whatever order they arrive in.`);
    sec("Rebasing is a grid");
    md(r`A client with pending edits $a_1, \ldots, a_m$ hears of server edits $b_1, \ldots, b_n$ made concurrently. It must rewrite the $b$'s to follow its $a$'s, and the server must rewrite the $a$'s to follow its $b$'s, and the two texts must meet. Lay the two sequences out as the sides of a grid: each square has $a_i$ and $b_j$ on two sides, $T(b_j, a_i)$ and $T(a_i, b_j)$ on the other two, and closes by TP1. Rewriting one edit past a sequence is a row of squares; rewriting a sequence past a sequence is the whole grid.`);
    lean(`namespace Jupiter

variable {Op S : Type}

/-- Apply a sequence of edits, first to last. -/
def applyAll (apply : Op → S → S) : List Op → S → S
  | [], s => s
  | o :: os, s => applyAll apply os (apply o s)

/-- One edit ‹a› past a sequence ‹bs›: ‹a› rewritten to follow all of ‹bs›, and ‹bs› rewritten to follow ‹a›. A row of the grid. -/
def past (T : Op → Op → Op) (a : Op) : List Op → Op × List Op
  | [] => (a, [])
  | b :: bs => ((past T (T a b) bs).1, T b a :: (past T (T a b) bs).2)

/-- A sequence ‹as› past a sequence ‹bs›: the grid, a row at a time. -/
def rebase (T : Op → Op → Op) : List Op → List Op → List Op × List Op
  | [], bs => ([], bs)
  | a :: as, bs =>
    ((past T a bs).1 :: (rebase T as (past T a bs).2).1, (rebase T as (past T a bs).2).2)

/-- TP1: two concurrent edits, each rewritten past the other, meet. -/
def TP1 (apply : Op → S → S) (T : Op → Op → Op) : Prop :=
  ∀ a b s, apply (T b a) (apply a s) = apply (T a b) (apply b s)

/-- A row closes: induction on the length of ‹bs›, one square per step. -/
theorem past_meets (apply : Op → S → S) (T : Op → Op → Op) (h : TP1 apply T) :
    ∀ (bs : List Op) (a : Op) (s : S),
      applyAll apply (past T a bs).2 (apply a s) = apply (past T a bs).1 (applyAll apply bs s)
  | [], a, s => rfl
  | b :: bs, a, s => by
    simp only [past, applyAll]
    rw [h a b s]
    exact past_meets apply T h bs (T a b) (apply b s)

/-- The grid closes: induction on the length of ‹as›, one row per step. -/
theorem tiling (apply : Op → S → S) (T : Op → Op → Op) (h : TP1 apply T) :
    ∀ (as bs : List Op) (s : S),
      applyAll apply (rebase T as bs).2 (applyAll apply as s)
        = applyAll apply (rebase T as bs).1 (applyAll apply bs s)
  | [], bs, s => rfl
  | a :: as, bs, s => by
    simp only [rebase, applyAll]
    rw [tiling apply T h as (past T a bs).2 (apply a s), past_meets apply T h bs a s]

end Jupiter`.replace(/‹|›/g, "`"));
    md(r`
> [!note] No termination argument
> [Rewriting systems](#course=systems&lesson=10) got confluence from two facts: every critical pair joins (local confluence), and rewriting stops (termination). Newman's lemma needs both, because closing one diamond can open new forks, and only termination says that this stops. The grid has no such problem. $T$ supplies both sides that close each square, so closing a square opens nothing; the grid is $m \times n$ from the start, and the induction is on the two lengths. ‹tiling› uses TP1 and nothing else, for any edits and any states.
`);
    md(r`The course's transform, with the edits of [Collaborative text](#course=crdt&lesson=10&app=1), on "cat": the client has typed an s at the end and deleted the c; the server has meanwhile committed a b at the front and the deletion of the a.`);
    lean(collabCore("Jupiter", r`def text (s : List Char) : String := String.ofList s

def mine : List Op := [.ins 3 's' 1, .del 0]
def theirs : List Op := [.ins 0 'b' 2, .del 2]

#eval rebase T mine theirs
#eval text (applyAll Op.apply (rebase T mine theirs).2 (applyAll Op.apply mine "cat".toList))   -- the client
#eval text (applyAll Op.apply (rebase T mine theirs).1 (applyAll Op.apply theirs "cat".toList))   -- the server`));
    md(r`Both read "bts". ‹tiling› says they always will, given TP1 for $T$. Here that is checked on this grid only; lesson 8 proves TP1 for this $T$ on every text, for edits that make sense on it.`);
    sec("Why one order makes TP1 enough");
    md(r`Three sites needed TP2 because a third edit $c$ could be rewritten past two concurrent edits $a$ and $b$ along two paths, $a$ then $T(b, a)$, or $b$ then $T(a, b)$, and the two had to agree. With a server, that never happens:

- Every edit the server has committed has **one** rewritten form: the one in the log, at its version. Every client receives that form and applies it in version order, so all clients apply the same shared edits, rewritten the same way.
- A client rewrites only against its **own** edits that are not yet shared, in-flight and pending. Those exist at that client alone; no one else will rewrite them along another path.
- The server rewrites a batch only past log entries after its base, in log order: one path again.

Every rewrite is a square of one grid between one client's unshared edits and the server's log. Two sites, so TP1.`);
    md(r`
> [!mistake]
> "One central order" means one place that decides the next version. It need not be one machine, and one machine is not enough if it can hand out the same version twice. The next lesson breaks this on purpose.
`);
    sec("A client and a server in Lean");
    lean(`namespace Jupiter

/-- A client: its text, the last server version it has applied, the batch it has sent and not seen
acknowledged, and the edits typed since. -/
structure Client where
  text : List Char
  ver : Nat
  flight : List Op := []
  pending : List Op := []
  deriving Repr

/-- Type an edit: it applies at once and waits in the queue. -/
def Client.edit (c : Client) (o : Op) : Client := { c with text := o.apply c.text, pending := c.pending ++ [o] }

/-- Send the queue as the next batch, if none is in flight. -/
def Client.send (c : Client) : Client :=
  if c.flight.isEmpty then { c with flight := c.pending, pending := [] } else c

/-- The batch is committed; its last edit is version ‹v›. -/
def Client.ack (c : Client) (v : Nat) : Client := { c with ver := v, flight := [] }

/-- Another client's edit, as the server committed it at version ‹c.ver + 1›: rewritten past this
client's unacknowledged edits, which are rewritten past it. -/
def Client.remote (c : Client) (o : Op) : Client :=
  { c with text := (past T o (c.flight ++ c.pending)).1.apply c.text, ver := c.ver + 1,
           flight := (past T o (c.flight ++ c.pending)).2.take c.flight.length,
           pending := (past T o (c.flight ++ c.pending)).2.drop c.flight.length }

/-- The server's commit: a batch typed against version ‹base›, rebased past the log after it. -/
def commit (log : List Op) (base : Nat) (batch : List Op) : List Op :=
  log ++ (rebase T batch (log.drop base)).1

end Jupiter`.replace(/‹|›/g, "`"));
    md(r`Client 1 types an s at the end of "cat" and sends it. Before the acknowledgement, the server's version 1 arrives: client 2 deleted the c. The client rewrites the delete past its in-flight insert and applies it; the server commits the insert, typed against version 0, past the delete:`);
    lean(r`open Jupiter in
#eval text ((((Client.mk "cat".toList 0 [] []).edit (.ins 3 's' 1)).send.remote (.del 0)).text)
open Jupiter in
#eval text (applyAll Op.apply (commit [.del 0] 0 [.ins 3 's' 1]) "cat".toList)`);
    sec("Exercises");
    ex("reach(Hold, w3 = here ∧ w2 = sent)", r`In ‹Hold›, can version 3 be waiting at the client while version 2 is still on its way? Answer ‹true› or ‹false›.`, [r`The network delivers in either order; only applying is guarded.`], { hide: true });
    ex("invariant(Eager, w2 = used → w3 = used)", r`And the other way round: in ‹Eager›, is version 3 always used once version 2 is? Answer ‹true› or ‹false›.`, [r`Version 2 can be used before version 3 has even arrived.`], { hide: true });
    lx(r`theorem Jupiter.rebase_nil_right {E : Type} (T : E → E → E) : ∀ (as : List E), Jupiter.rebase T as [] = (as, []) := by`, r`A client whose base is the server's latest version has nothing to rebase past. Prove that rebasing over no server edits changes nothing.`, r`  intro as
  induction as with
  | nil => rfl
  | cons a as ih => simp only [Jupiter.rebase, Jupiter.past, ih]`, [
      r`Induction on ‹as›.`,
      r`In the step, unfold ‹rebase› and ‹past› and use the hypothesis: ‹simp only [Jupiter.rebase, Jupiter.past, ih]›.`,
    ]);
    md(r`
> [!summary]
> The server keeps a log and hands out versions; a client applies its own edits at once, keeps one batch in flight and a queue pending, applies the server's edits in version order, and rewrites each past its own unshared edits. Rebasing a sequence over a sequence is a grid of TP1 squares, and ‹tiling› proves it closes by induction on the two lengths, with no termination argument. One order means every shared edit has one rewritten form and every rewrite is between two sites: TP1 is enough.
`);
    md(r`The proof assumed one order. Next: what a real server has to do to have one, when several machines take commits.`);
  });

  add("02-optimistic.chalk", "Optimistic concurrency on a versioned record", "The lost update between two workers; a conditional write on the version and the read, rewrite, write, retry loop; a log that forks into a diamond, and the TP2 failure it brings back; why the server's one site is its version counter, and retries made harmless with an idempotency key.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Optimistic concurrency on a versioned record");
    md(r`
> [!goal]
> See how a server that runs on several workers can lose the one order lesson 1 relied on, keep it with a conditional write on a version, and make the client's retries safe.
`);
    md(r`A server under load runs many stateless **workers**, each of which handles a batch from start to finish: it reads the document's record (its version and log) from a shared store, rewrites the batch past the log entries after its base, and writes the record back with the batch appended. No worker remembers anything between batches. The record is the only shared state.`);
    sec("The lost update, again");
    md(r`Two workers commit at once. Each reads the version, then writes the version it read plus one, and adds its edit to the count ‹n› of log entries. This is the lost update of the systems course's [first lesson](#course=systems&lesson=1), with a version in place of a counter:`);
    m(`let Blind = system(
  var ver in 1..3
  var n in 1..3
  var a in 0..3
  var b in 0..3
  var p in {read, write, done}
  var q in {read, write, done}
  init ver = 1 ∧ n = 1 ∧ a = 0 ∧ b = 0 ∧ p = read ∧ q = read
  action pread when p = read do a := ver, p := write
  action pwrite when p = write do ver := a + 1, n := n + 1, p := done
  action qread when q = read do b := ver, q := write
  action qwrite when q = write do ver := b + 1, n := n + 1, q := done
)`);
    md(r`
> [!try]
> Each commit is one log entry with one new version. Can the number of entries and the version disagree?
`);
    m("invariant(Blind, n = ver)", { step: 0 });
    md(r`Both workers read version 1, and both write version 2. Two edits now claim to be the successor of version 1. The log is no longer a line, one edit per version; it is a **diamond**.`);
    sec("The conditional write");
    md(r`
> [!definition] Conditional write
> A **conditional write** replaces a record only if a field still has the value the writer read, in one step: a conditional put on a version attribute, as a key-value store provides, or a compare-and-set. If the field has changed, the write fails and changes nothing.
`);
    md(r`A worker then runs a loop: **read** the record, **rewrite** the batch past the entries after its base, **write** conditionally on the version it read, and on a conflict, **retry** from the read, which brings the newer entries to rewrite past.`);
    m(`let Cond = system(
  var ver in 1..3
  var n in 1..3
  var a in 0..3
  var b in 0..3
  var p in {read, write, done}
  var q in {read, write, done}
  init ver = 1 ∧ n = 1 ∧ a = 0 ∧ b = 0 ∧ p = read ∧ q = read
  action pread when p = read do a := ver, p := write
  action pcommit when p = write ∧ ver = a do ver := ver + 1, n := n + 1, p := done
  action pretry when p = write ∧ ver ≠ a do p := read
  action qread when q = read do b := ver, q := write
  action qcommit when q = write ∧ ver = b do ver := ver + 1, n := n + 1, q := done
  action qretry when q = write ∧ ver ≠ b do q := read
)`);
    m("invariant(Cond, n = ver)");
    md(r`The check and the write are one action, as the atomic lock of [Mutual exclusion](#course=systems&lesson=3) made its check and take one. The guard ‹ver = a› is the condition; ‹pretry› is the loop going round.`);
    sec("What a diamond does to clients");
    md(r`Take "abc" at version 1, and three edits typed against it: $a$ inserts x at 1 (site 2), $b$ deletes position 1, the b (site 3), and $c$ inserts y at 2 (site 1). Workers 1 and 2 commit $a$ and $b$ without the condition, both as version 2. Worker 3 then takes $c$ and reads the log in its stored order, $a$ then $b$: it rewrites $b$ for $a$ and $c$ past both. The client that typed $c$ received the broadcasts the other way round, $b$ and then $a$, and rebased in that order.`);
    lean(collabCore("Occ", r`def a : Op := .ins 1 'x' 2
def b : Op := .del 1
def c : Op := .ins 2 'y' 1

#eval run [a, T b a] "abc"
#eval run [b, T a b] "abc"
-- worker 3: c past a, then past b rewritten for a
#eval run [a, T b a, T (T c a) (T b a)] "abc"
-- the client: c past b, then past a rewritten for b
#eval run [b, T a b, T (T c b) (T a b)] "abc"`));
    md(r`Both agree on $a$ and $b$, "axc", by TP1. They disagree on $c$: the server's text is "axyc" and the client's "ayxc". After the delete, x and y both sit at position 1, a tie that was not a tie when they were typed, and the two paths break it differently: the false tie of [Collaborative text](#course=crdt&lesson=10&app=1)'s TP2 example, from a server this time. Two edits with one version gave $b$ two rewritten forms, and lesson 1's argument needed one.`);
    md(r`
> [!note] The site is the conditional write
> Lesson 1's server was one site. With many workers, the site is not any worker: it is the version counter together with its conditional write, the one place where "the next version" is decided. Any number of workers that commit through one conditional write on one version form a single site, and the log stays a line. A worker that writes around it, or two stores that each hand out versions, is a second site, and TP1 is no longer enough.
`);
    sec("Retries and duplicates");
    md(r`A client that hears no acknowledgement cannot tell a lost batch from a lost reply, so it sends the batch again: [Effectively-once delivery](#course=systems&lesson=8)'s duplicate. Applied twice, an insert types its character twice. The fix is that lesson's: give each batch an **idempotency key** (the client and its own count of batches), and let the server commit a key once; a batch it has seen is answered with the acknowledgement it already gave. The key goes in the same conditional write as the entry, so a retry and the first attempt cannot both succeed.`);
    lean(`namespace Occ

/-- The server's record: the log, each entry with the key of the batch it came from. -/
structure Record where
  log : List (Nat × List Op)
  deriving Repr

/-- Commit a batch under a key, unless that key is already in the log. -/
def submit (r : Record) (key : Nat) (batch : List Op) : Record :=
  if r.log.any (·.1 == key) then r else ⟨r.log ++ [(key, batch)]⟩

#eval (submit (submit ⟨[]⟩ 7 [.ins 0 'x' 1]) 7 [.ins 0 'x' 1]).log.length

end Occ`);
    sec("Exercises");
    ex("reach(Cond, p = read ∧ q = done ∧ a = 1)", r`In ‹Cond›, can a worker have to go back and read again after the other committed? Answer ‹true› or ‹false›.`, [r`Let both read version 1, then let ‹q› commit first.`], { hide: true });
    ex("reach(Cond, p = done ∧ q = done)", r`Do both workers' batches get committed in some run of ‹Cond›? Answer ‹true› or ‹false›.`, []);
    lx(r`theorem Occ.submit_twice (r : Occ.Record) (key : Nat) (batch : List Occ.Op) :
    Occ.submit (Occ.submit r key batch) key batch = Occ.submit r key batch := by`, r`Prove that a batch submitted twice under one key is committed once.`, r`  unfold Occ.submit
  by_cases h : r.log.any (·.1 == key) <;> simp [h]`, [
      r`Unfold ‹submit› and split on whether the key was already in the log: ‹by_cases h : r.log.any (·.1 == key)›.`,
      r`If it was not, the inner submit appends an entry with that key, so the outer one finds it: ‹simp [h]› knows ‹List.any_append›.`,
    ]);
    md(r`
> [!summary]
> Workers that read a version and write it plus one lose an update: two commits get one version, and the log forks into a diamond. Readers then rebase along different paths and diverge, the TP2 false tie again ("axyc" against "ayxc"). A conditional write on the version, in a read, rewrite, write, retry loop, keeps the log a line: the server's one site is its version counter and conditional write, however many workers use them. Retries are made harmless with an idempotency key per batch, committed in the same write.
`);
    md(r`A batch is several edits sent as one. What is the one edit they amount to?`);
  });

  /** Lesson 3's associativity proof: a case for each way the three edits can start, each one unfolding
   *  ‹compose› and using the statement for shorter edits. */
  const assocCases = (() => {
    const out = ["  | a, b, [] => by simp only [compose]", "  | a, b, .ins x :: c => by simp only [compose]; congr 1; exact compose_assoc a b c"];
    const step = "by simp only [compose] <;> first | rfl | exact compose_assoc _ _ _ | (congr 1; exact compose_assoc _ _ _)";
    for (const ch of ["keep", "del"]) {
      out.push(`  | a, [], .${ch} :: c => by simp only [compose, compose_nil_left]`,
        `  | a, .ins y :: b, .${ch} :: c => ${step}`);
      for (const bh of ["keep", "del"]) out.push(
        `  | [], .${bh} :: b, .${ch} :: c => by simp only [compose, compose_nil_left]`,
        `  | .ins z :: a, .${bh} :: b, .${ch} :: c => ${step}`,
        `  | .keep :: a, .${bh} :: b, .${ch} :: c => ${step}`,
        `  | .del :: a, .${bh} :: b, .${ch} :: c => by simp only [compose]; congr 1; rw [compose_assoc a]; simp only [compose]`);
    }
    return out.join("\n");
  })();

  add("03-composing.chalk", "Composing edits", "One edit that does two: composition is a monoid, applying the composite is applying one then the other, and it is neither commutative nor idempotent, so a queue rolled up by composition keeps its order; then runs of retain, insert and delete with formatting, and concurrent formatting by priority.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Composing edits");
    md(r`
> [!goal]
> Compose two edits into one, prove that the composite does what the two did one after the other, find the laws composition has and the two it lacks, and extend edits to formatted text.
`);
    md(r`A client's pending queue can grow to hundreds of keystrokes while a batch is in flight. Sending them as one edit is smaller, and rebasing one edit is cheaper than rebasing hundreds. That needs **composition**: one edit that does what two did in turn.`);
    sec("Edits as steps");
    md(r`Lesson 1's edits name a position. To compose them, write an edit instead as a walk along the text: for each character, **keep** it or **delete** it, and **insert** new characters between. Past the edit's last step, the rest of the text is kept. Inserting x at position 1 is ‹[keep, ins 'x']›; deleting position 2 is ‹[keep, keep, del]›.`);
    lean(`namespace Compose

/-- One step of an edit, read left to right along the text: keep the next character, insert one, or delete the next. -/
inductive Step where
  | keep
  | ins (c : Char)
  | del
  deriving Repr, DecidableEq

/-- An edit is a list of steps; past its last step, the text is kept. -/
abbrev Edit := List Step

def apply : Edit → List Char → List Char
  | [], s => s
  | .ins c :: e, s => c :: apply e s
  | .keep :: e, x :: s => x :: apply e s
  | .del :: e, _ :: s => apply e s
  | .keep :: e, [] => apply e []
  | .del :: e, [] => apply e []

/-- ‹compose a b›: one edit that does ‹a›, then ‹b›. ‹b›'s steps walk along ‹a›'s output: ‹b›'s inserts go in
as they are, ‹a›'s deletes happen before ‹b› sees anything, and each keep or delete of ‹b› meets what ‹a›
kept or inserted. -/
def compose : Edit → Edit → Edit
  | a, [] => a
  | a, .ins c :: b => .ins c :: compose a b
  | [], b => b
  | .del :: a, b => .del :: compose a b
  | .ins _ :: a, .del :: b => compose a b
  | .ins c :: a, .keep :: b => .ins c :: compose a b
  | .keep :: a, .keep :: b => .keep :: compose a b
  | .keep :: a, .del :: b => .del :: compose a b

def run (e : Edit) (t : String) : String := String.ofList (apply e t.toList)

#eval compose [.keep, .ins 'x'] [.keep, .keep, .keep, .del]
#eval run (compose [.keep, .ins 'x'] [.keep, .keep, .keep, .del]) "abcd"
#eval run [.keep, .keep, .keep, .del] (run [.keep, .ins 'x'] "abcd")

end Compose`.replace(/‹|›/g, "`"));
    md(r`Inserting x after the a and then deleting the third character of the result (the c, now that x has moved it) is one edit that keeps a, inserts x, keeps b and deletes c.`);
    sec("A monoid");
    md(r`
> [!definition] Monoid
> A **monoid** is a set with an operation that is **associative**, $(a \cdot b) \cdot c = a \cdot (b \cdot c)$, and has an **identity** $e$, with $e \cdot a = a = a \cdot e$. A semilattice ([Semilattices](#course=order-lattices&lesson=5)) is a monoid that is also commutative and idempotent.
`);
    md(r`Composition is a monoid with the empty edit as identity, and composing is applying one edit after the other, on any text the first edit fits: one that does not keep or delete past its end.`);
    lean(`namespace Compose

/-- How many characters of its text an edit reads: its keeps and deletes. -/
def reads : Edit → Nat
  | [] => 0
  | .ins _ :: e => reads e
  | _ :: e => reads e + 1

/-- Composing is applying one after the other, on any text the first edit fits. -/
theorem apply_compose : ∀ (a b : Edit) (s : List Char), reads a ≤ s.length →
    apply (compose a b) s = apply b (apply a s)
  | [], [], s, _ => by simp only [compose, apply]
  | _ :: _, [], s, _ => by simp only [compose, apply]
  | a, .ins c :: b, s, h => by
    cases a <;> simp only [compose, apply] <;> rw [apply_compose _ b s h] <;> rfl
  | [], .keep :: b, s, _ => by simp only [compose, apply]
  | [], .del :: b, s, _ => by simp only [compose, apply]
  | .del :: a, .keep :: b, x :: s, h => by
    simp only [compose, apply]; exact apply_compose a _ s (by simp [reads] at h; omega)
  | .del :: a, .del :: b, x :: s, h => by
    simp only [compose, apply]; exact apply_compose a _ s (by simp [reads] at h; omega)
  | .ins _ :: a, .del :: b, s, h => by
    simp only [compose, apply]; exact apply_compose a b s h
  | .ins c :: a, .keep :: b, s, h => by
    simp only [compose, apply]; rw [apply_compose a b s h]
  | .keep :: a, .keep :: b, x :: s, h => by
    simp only [compose, apply]; rw [apply_compose a b s (by simp [reads] at h; omega)]
  | .keep :: a, .del :: b, x :: s, h => by
    simp only [compose, apply]; exact apply_compose a b s (by simp [reads] at h; omega)
  | .del :: _, .keep :: _, [], h => by simp [reads] at h
  | .del :: _, .del :: _, [], h => by simp [reads] at h
  | .keep :: _, .keep :: _, [], h => by simp [reads] at h
  | .keep :: _, .del :: _, [], h => by simp [reads] at h
termination_by a b => a.length + b.length

/-- The empty edit is the identity, on either side. -/
theorem compose_nil_left : ∀ (b : Edit), compose [] b = b
  | [] => by simp only [compose]
  | .ins c :: b => by simp only [compose, compose_nil_left b]
  | .keep :: b => by simp only [compose]
  | .del :: b => by simp only [compose]

theorem compose_nil_right (a : Edit) : compose a [] = a := by cases a <;> simp only [compose]

/-- Composition is associative, as edits: the same list of steps, however three edits are grouped. -/
theorem compose_assoc : ∀ (a b c : Edit), compose (compose a b) c = compose a (compose b c)
${assocCases}
termination_by a b c => a.length + b.length + c.length

end Compose`);
    md(r`Both proofs follow ‹compose›: a case for each way the edits can start, each one unfolding a step and using the statement for shorter edits. The hypothesis of ‹apply_compose› is needed. On the empty text, ‹[keep, ins 'z']› finds nothing to keep and gives "z"; then ‹[keep, del]› keeps the z. But ‹compose› pairs the second edit's keep with the first edit's keep, as if that had kept a character, and its delete with the z: the composite is ‹[keep]›, which gives "". The first edit read past the end of its text, and then it is not about that text.`);
    sec("What composition lacks");
    md(r`
> [!try]
> Is typing x then y the same as typing y then x? Is typing x twice the same as typing it once?
`);
    lean(r`#eval (Compose.run (Compose.compose [.ins 'x'] [.ins 'y']) "ab", Compose.run (Compose.compose [.ins 'y'] [.ins 'x']) "ab")
#eval (Compose.run (Compose.compose [.ins 'x'] [.ins 'x']) "ab", Compose.run [.ins 'x'] "ab")

-- ‹compose› is defined by well-founded recursion, which ‹decide› does not unfold; ‹simp› uses its equations
example : Compose.apply (Compose.compose [.ins 'x'] [.ins 'y']) "ab".toList
    ≠ Compose.apply (Compose.compose [.ins 'y'] [.ins 'x']) "ab".toList := by simp [Compose.compose, Compose.apply]
example : Compose.apply (Compose.compose [.ins 'x'] [.ins 'x']) "ab".toList
    ≠ Compose.apply [.ins 'x'] "ab".toList := by simp [Compose.compose, Compose.apply]`.replace(/‹|›/g, "`"));
    md(r`Neither commutative nor idempotent. Even overwriting, which is idempotent, is not commutative. A one-character document with three edits, ‹id› (change nothing) and "set it to x" and "set it to y", composed left to right:`);
    m("let W = op({id, x, y}; [id, x, y; x, x, y; y, x, y])");
    m("associative(W)");
    m("commutative(W)", { work: true });
    md(r`
> [!mistake]
> A queue of edits is not a set of updates to merge. [Semilattices](#course=order-lattices&lesson=5) found the laws a merge needs so that order, grouping and repetition do not matter; composition has only one of them, associativity. So a queue may be rolled up in any grouping (‹compose_assoc›: compose the first hundred keystrokes, then the next, or pairs at a time), but never in another order, and never with a repeat. A queue that rolls edits up with a merge, or that sorts or deduplicates them, changes what the user typed.
`);
    sec("Runs and formatting");
    md(r`Rich-text editors usually write an edit as **runs** rather than single steps: retain $n$ characters, insert a string, delete $n$ characters (a format often called a delta). A run of retains can also carry **attributes**: "make these characters bold", "set their colour". Runs are steps compressed, so their composition is the one above, run length aside:`);
    lean(`namespace Compose

/-- A run: keep ‹n› characters, insert a string, or delete ‹n›. -/
inductive Run where
  | retain (n : Nat)
  | insert (s : String)
  | delete (n : Nat)
  deriving Repr

def Run.steps : Run → Edit
  | .retain n => List.replicate n .keep
  | .insert s => s.toList.map .ins
  | .delete n => List.replicate n .del

def runs (rs : List Run) : Edit := rs.flatMap Run.steps

#eval run (runs [.retain 6, .delete 5, .insert "there"]) "hello world"

end Compose`);
    md(r`Formatting changes on one character transform like edits. Two people make the same word bold and not bold at once: a format change sets some attributes and leaves the rest, and of two concurrent changes to one attribute, the one with **priority** keeps its value; the other drops that attribute and keeps the rest of its change. Priority is a tie-break, as the site was for two inserts at one place: arbitrary, but the same at every site.`);
    lean(`namespace Compose

/-- A character's format: a value for each attribute it has. -/
abbrev Format := String → Option String

/-- A format change: a new value for each attribute it sets, ‹none› for those it leaves alone. -/
abbrev Change := String → Option String

def Change.apply (c : Change) (f : Format) : Format := fun k => (c k).or (f k)

/-- ‹c›, rewritten past a concurrent ‹d›. With priority, ‹c› keeps everything; without, it drops what ‹d› sets. -/
def Change.T (c d : Change) (priority : Bool) : Change :=
  fun k => if priority then c k else if (d k).isSome then none else c k

def bold : Change := fun k => if k = "bold" then some "true" else none
def plainRed : Change := fun k => if k = "bold" then some "false" else if k = "color" then some "red" else none
def none₀ : Format := fun _ => none

-- bold has priority: both sites end bold, and red
#eval ((plainRed.T bold false).apply (bold.apply none₀) "bold", (bold.T plainRed true).apply (plainRed.apply none₀) "bold")
#eval ((plainRed.T bold false).apply (bold.apply none₀) "color", (bold.T plainRed true).apply (plainRed.apply none₀) "color")

end Compose`.replace(/‹|›/g, "`"));
    sec("Exercises");
    ex("identity(W)", r`Which element of ‹W› is its identity?`, [r`The edit that changes nothing.`]);
    ex("idempotent(W)", r`Is overwriting idempotent: is setting the character to x twice the same as once? Answer ‹true› or ‹false›.`, [r`Read the diagonal of the table.`], { hide: true });
    lx(r`theorem Compose.change_tp1 (c d : Compose.Change) (f : Compose.Format) :
    (d.T c false).apply (c.apply f) = (c.T d true).apply (d.apply f) := by`, r`Prove TP1 for format changes: ‹c› with priority, ‹d› without, on any format.`, r`  funext k
  simp only [Compose.Change.apply, Compose.Change.T]
  cases hc : c k <;> cases hd : d k <;> simp [Option.or]`, [
      r`Two formats are equal when they agree on every attribute: ‹funext k›.`,
      r`Unfold ‹Change.apply› and ‹Change.T›, then split on what ‹c› and ‹d› say about ‹k›: ‹cases hc : c k <;> cases hd : d k›.`,
    ]);
    md(r`
> [!summary]
> Edits compose: ‹apply (compose a b) = apply b ∘ apply a› on any text the first fits, composition is associative and has the empty edit as identity, so edits form a monoid. It is not commutative and not idempotent, so a queue may be rolled up in any grouping but must keep its order and its repeats, which a merge would not. Runs of retain, insert and delete are steps compressed, and attributes on retains transform with a priority to break the tie.
`);
    md(r`An edit moves the text under everything that points into it: cursors, selections, comments. Next: moving them with it.`);
  });

  app("03a-patches.chalk", "Patches as morphisms", "Edits as arrows between texts, composition as their composition, and the merge of two concurrent inserts as a pushout: the merged order is a partial order, and the tie-break is what makes it a text.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Patches as morphisms");
    md(r`
> [!goal]
> Read edits as arrows from one text to another, and a merge of two concurrent edits as the smallest text both lead into; see where that picture needs a tie-break.
`);
    md(r`An application of lesson 3, outside the course's order. Lesson 3's edits composed into a monoid. A monoid has one object; edits have two ends, the text before and the text after, and an edit only composes with one that starts where it ends. That is a **category**: texts as objects, edits as arrows, composition and the empty edit as before.`);
    sec("An insert is an embedding");
    md(r`For inserts, the arrow is visible in the texts: the old text sits inside the new one, in order, as a **sublist**. Composition of inserts is composition of embeddings.`);
    lean(`namespace Patches

def insAt : Nat → Char → List Char → List Char
  | 0, x, s => x :: s
  | _ + 1, x, [] => [x]
  | p + 1, x, y :: s => y :: insAt p x s

end Patches`);
    lx(r`theorem Patches.sublist_insAt (x : Char) : ∀ (p : Nat) (s : List Char), s.Sublist (Patches.insAt p x s) := by`, r`Prove that an insert keeps the old text, in order, inside the new one.`, r`  intro p s
  induction s generalizing p with
  | nil => cases p <;> exact List.Sublist.slnil.cons _
  | cons y s ih =>
    cases p with
    | zero => exact (List.Sublist.refl _).cons _
    | succ p => exact (ih p).cons_cons y`, [
      r`Induction on ‹s›, for every ‹p›, then cases on ‹p›.`,
      r`‹List.Sublist.cons› adds an element on the right only; ‹List.Sublist.cons_cons› adds the same element on both sides.`,
    ]);
    sec("A merge is a pushout");
    md(r`Two concurrent edits $a : s \to s_a$ and $b : s \to s_b$ start from one text. A merge is a text $m$ with edits $s_a \to m$ and $s_b \to m$ such that both ways round from $s$ agree: TP1's square. The best merge is the **pushout**: a merge through which every other merge factors, the least text that both lead into, adding nothing either side did not.`);
    md(r`For inserts, order theory computes it. Take "ab", and two inserts between a and b: x by one person and y by another. A text is a chain of characters; each side knows its chain, and the merge must contain both orders and nothing more:`);
    m("let Mg = poset({a, x, y, b}; a < x, x < b, a < y, y < b)");
    m("le(Mg, x, y)");
    m("le(Mg, y, x)");
    md(r`
> [!note] The pushout is not a text
> The least order containing both sides has x and y incomparable: nothing either person did puts one before the other. A text needs a chain. So the pushout of the two inserts exists among partial orders of characters, and not among texts; choosing a chain above it (x before y, or y before x) adds information that neither edit had. That choice is the tie-break by site of lesson 1, and the RGA's order on ids in [Collaborative text](#course=crdt&lesson=10&app=1). Mimram and Di Giusto, "A Categorical Theory of Patches", develop patches as morphisms and merging as pushouts in full; this notebook builds only the smallest piece of the idea, for inserts, and does not follow their construction.
`);
    sec("Exercises");
    ex("join(Mg, x, y)", r`In the merged order, what is the least character after both x and y?`, [r`Both inserts went before the b.`]);
    md(r`
> [!summary]
> Edits are arrows between texts and compose as arrows do; an insert embeds the old text in the new one. A merge of two concurrent edits is a square, and the best merge a pushout. For two inserts at one place the pushout is a partial order in which the two characters are incomparable: a text needs a tie-break on top.
`);
  });

  add("04-positions.chalk", "Mapping positions", "Moving a cursor, a selection or a comment's anchor through an edit, with a bias for text typed exactly there; the map is monotone, so ranges stay ranges; a range whose text is deleted collapses, and the policy that keeps it, flagged.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Mapping positions");
    md(r`
> [!goal]
> Move a position through an edit, prove that the move keeps positions in order, and decide what happens to a comment whose text has been deleted.
`);
    md(r`Not only edits point into the text. A cursor, a selection, a comment anchored to a phrase: each is a **position**, a gap between two characters numbered from 0, or a pair of them. When an edit arrives, every position must move with the text, or it points at the wrong place, as Bob's delete did in [Collaborative text](#course=crdt&lesson=10&app=1).`);
    sec("Bias");
    md(r`An insert at $p$ moves every position after $p$ one place right and leaves those before it. A position exactly at $p$ could go either way: a cursor where someone else types should usually stay before their text, and a cursor where you type goes after yours. That choice is the position's **bias**, left or right. A delete at $p$ removes the character between gaps $p$ and $p + 1$, and the two gaps become one.`);
    lean(`namespace Anchor

/-- An edit, as far as a position cares: an insert at ‹p›, or a delete at ‹p›. -/
inductive Op where
  | ins (p : Nat)
  | del (p : Nat)
  deriving Repr, DecidableEq

/-- Which way a position goes when text is inserted exactly there. -/
inductive Bias where
  | left   -- stay before the new text
  | right  -- move past it
  deriving Repr, DecidableEq

/-- Where position ‹k› is after the edit. -/
def map (b : Bias) : Op → Nat → Nat
  | .ins p, k => if k < p ∨ (k = p ∧ b = .left) then k else k + 1
  | .del p, k => if k ≤ p then k else k - 1

#eval (List.range 6).map (map .left (.ins 2))
#eval (List.range 6).map (map .right (.ins 2))
#eval (List.range 6).map (map .left (.del 2))

end Anchor`.replace(/‹|›/g, "`"));
    md(r`A text of five characters has positions 0 to 5. The same maps as the engine's maps between chains, with the insert at 2, right bias:`);
    m("let P6 = chain(6)");
    m("let P7 = chain(7)");
    m("let insR = map(P6, P7; 0->0, 1->1, 2->3, 3->4, 4->5, 5->6)");
    m("monotone(P6, P7, insR)");
    sec("Monotone");
    md(r`
> [!try]
> A selection runs from position 1 to position 4. Could an edit move its start past its end?
`);
    md(r`Not if mapping is **monotone**, in the sense of [Special elements and monotone maps](#course=order-lattices&lesson=2): $k \le m$ implies $\mathrm{map}(k) \le \mathrm{map}(m)$. Positions are a chain, and an edit maps the chain of the old text into the chain of the new one, keeping order. So whatever was before something stays before it, or lands on it.`);
    lean(`namespace Anchor

theorem map_monotone (b : Bias) (o : Op) {k m : Nat} (h : k ≤ m) : map b o k ≤ map b o m := by
  cases b <;> cases o <;> simp only [map, reduceCtorEq, and_true, and_false, or_false] <;> split <;> split <;> omega

/-- Left bias never goes further than right bias. -/
theorem map_left_le_right (o : Op) (k : Nat) : map .left o k ≤ map .right o k := by
  cases o <;> simp only [map, reduceCtorEq, and_true, and_false, or_false] <;> split <;> (try split) <;> omega

end Anchor`);
    md(r`A map that is not monotone, such as one that mirrors the text, turns selections inside out:`);
    m("let mirror = map(P6, P7; 0->6, 1->5, 2->3, 3->2, 4->1, 5->0)");
    m("monotone(P6, P7, mirror)", { work: true });
    sec("Ranges and anchors");
    md(r`A range is two positions, a start and an end. Give its start left bias and its end right bias: text typed at either edge joins the range, and by the two theorems a range with start $\le$ end keeps start $\le$ end. (The other choice, start right and end left, keeps typed text out but can turn an empty range inside out: an insert at its one position moves the start past the end. A range of that kind needs a clamp.)`);
    md(r`
> [!try]
> A comment is anchored to "bc" in "abcd", positions 1 to 3. Someone deletes the b and then the c. Where is the comment?
`);
    lean(`namespace Anchor

/-- A range, from ‹start› to ‹stop›, and whether its text has been deleted. -/
structure Range where
  start : Nat
  stop : Nat
  orphaned : Bool := false
  deriving Repr, DecidableEq

/-- Map a range through an edit. A range that had text and has none left is kept, and flagged. -/
def Range.map (r : Range) (o : Op) : Range :=
  { start := Anchor.map .left o r.start, stop := Anchor.map .right o r.stop,
    orphaned := r.orphaned || (r.start < r.stop && Anchor.map .left o r.start == Anchor.map .right o r.stop) }

#eval [Op.del 1, Op.del 1].foldl Range.map ⟨1, 3, false⟩

theorem Range.map_ordered (r : Range) (o : Op) (h : r.start ≤ r.stop) : (r.map o).start ≤ (r.map o).stop :=
  Nat.le_trans (map_monotone .left o h) (map_left_le_right o r.stop)

/-- Anchors are mapped, never dropped. -/
theorem mapAll_length (rs : List Range) (o : Op) : (rs.map (·.map o)).length = rs.length := by simp

end Anchor`.replace(/‹|›/g, "`"));
    md(r`The range **collapses**: start and end meet at 1, with nothing between them. Each delete was fine on its own; the comment's text is simply gone. The same happens when the deletes are concurrent with the comment, on another client: once the server has ordered them, the client maps its anchor through each.`);
    md(r`
> [!definition] Orphaned anchors
> An anchor whose text has been deleted is **orphaned**. The policy here: an orphaned anchor is kept, at the place its text was, and flagged; it is never deleted by the mapping. A person can then see the comment and decide, and an undo that brings the text back finds the anchor still there.
`);
    md(r`
> [!mistake]
> Deleting collapsed anchors is the tempting tidy-up, and it loses a comment someone wrote because of an edit someone else made, possibly concurrently, without either of them deciding to. ‹mapAll_length› is the policy as a theorem: mapping keeps every anchor. Whether it stays flagged is the next exercise.
`);
    sec("Exercises");
    m("let P5 = chain(5)");
    m("let delm = map(P6, P5; 0->0, 1->1, 2->2, 3->2, 4->3, 5->4)");
    ex("monotone(P6, P5, delm)", r`‹delm› is the map of a delete at 2 on a text of five characters. Is it monotone? Answer ‹true› or ‹false›.`, [r`Gaps 2 and 3 become one gap; does anything overtake anything?`], { hide: true });
    lx(r`theorem Anchor.Range.map_keeps_flag (r : Anchor.Range) (o : Anchor.Op) (h : r.orphaned = true) : (r.map o).orphaned = true := by`, r`Prove that an orphaned anchor stays flagged through any edit, even one that types text back into it.`, r`  simp [Anchor.Range.map, h]`, [r`Unfold ‹Range.map›: the new flag is the old one, or something.`]);
    md(r`
> [!summary]
> A position moves through an edit: past an insert before it, back past a delete before it, and, for an insert exactly there, the way its bias says. The map is monotone, and left bias stays below right bias, so a range with its start biased left and its end right stays a range. A range whose text is deleted collapses; it is kept and flagged as orphaned, never dropped.
`);
    md(r`Collapsing is one way for content to vanish. Next: a theorem that the transform itself never loses what people typed.`);
  });

  /** Lesson 5's lemmas: what stands where after an insert or a delete. Lesson 8 states them again. */
  const PRESERVE_LEMMAS = r`theorem mem_insAt (x : Char) : ∀ (p : Nat) (s : List Char), x ∈ insAt p x s
  | 0, _ => List.mem_cons_self
  | _ + 1, [] => List.mem_cons_self
  | p + 1, _ :: s => List.mem_cons_of_mem _ (mem_insAt x p s)

theorem mem_insAt_of_mem {z : Char} (x : Char) : ∀ (p : Nat) (s : List Char), z ∈ s → z ∈ insAt p x s
  | 0, s, h => List.mem_cons_of_mem _ h
  | _ + 1, [], h => by cases h
  | p + 1, y :: s, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_insAt_of_mem x p s h)

theorem getElem?_insAt (x : Char) : ∀ (p : Nat) (s : List Char), p ≤ s.length → (insAt p x s)[p]? = some x
  | 0, s, _ => rfl
  | _ + 1, [], h => by simp at h
  | p + 1, _ :: s, h => by
    simp only [insAt, List.getElem?_cons_succ]; exact getElem?_insAt x p s (by simp at h; omega)

/-- Deleting at ‹q› keeps what stands at any other place ‹p›. -/
theorem mem_delAt {z : Char} : ∀ (l : List Char) (p q : Nat), l[p]? = some z → q ≠ p → z ∈ delAt q l
  | [], _, _, h, _ => by simp at h
  | y :: l, 0, 0, _, hq => absurd rfl hq
  | y :: l, 0, q + 1, h, _ => by simp at h; subst h; exact List.mem_cons_self
  | y :: l, p + 1, 0, h, _ => by simp only [delAt]; exact List.mem_of_getElem? h
  | y :: l, p + 1, q + 1, h, hq => by
    simp only [delAt]
    exact List.mem_cons_of_mem _ (mem_delAt l p q (by simpa using h) (by omega))

theorem getElem?_insAt_lt (x : Char) : ∀ (s : List Char) (p q : Nat), q < p → p ≤ s.length → (insAt p x s)[q]? = s[q]?
  | [], p + 1, q, _, h => by simp at h
  | y :: s, p + 1, 0, _, _ => rfl
  | y :: s, p + 1, q + 1, h, h' => by
    simp only [insAt, List.getElem?_cons_succ]; exact getElem?_insAt_lt x s p q (by omega) (by simp at h'; omega)
  | _, 0, q, h, _ => by omega

theorem getElem?_insAt_ge (x : Char) : ∀ (s : List Char) (p q : Nat), p ≤ q → (insAt p x s)[q + 1]? = s[q]?
  | s, 0, q, _ => rfl
  | [], p + 1, q, h => by cases q <;> simp [insAt]
  | y :: s, p + 1, 0, h => by omega
  | y :: s, p + 1, q + 1, h => by
    simp only [insAt, List.getElem?_cons_succ]; exact getElem?_insAt_ge x s p q (by omega)

theorem delAt_nil (p : Nat) : delAt p [] = [] := by cases p <;> rfl

theorem getElem?_delAt_lt : ∀ (s : List Char) (p q : Nat), q < p → (delAt p s)[q]? = s[q]?
  | [], p, q, _ => by simp [delAt_nil]
  | y :: s, p + 1, 0, _ => rfl
  | y :: s, p + 1, q + 1, h => by
    simp only [delAt, List.getElem?_cons_succ]; exact getElem?_delAt_lt s p q (by omega)
  | _ :: _, 0, q, h => by omega

theorem getElem?_delAt_gt : ∀ (s : List Char) (p q : Nat), p < q → (delAt p s)[q - 1]? = s[q]?
  | [], p, q, _ => by simp [delAt_nil]
  | y :: s, 0, q + 1, _ => by simp [delAt]
  | y :: s, p + 1, q + 1, h => by
    simp only [delAt]
    cases q with
    | zero => omega
    | succ q => simp only [Nat.add_sub_cancel, List.getElem?_cons_succ]; exact getElem?_delAt_gt s p (q + 1) (by omega)
  | _ :: _, _, 0, h => by omega`;
  /** Lesson 5's preservation theorems, for the course's transform (they need ‹Op.valid› and ‹Op.target›). */
  const PRESERVE_THMS = r`theorem insert_kept (b : Op) (s : List Char) (p : Nat) (x : Char) (i : Nat) (ha : p ≤ s.length) :
    x ∈ (T b (.ins p x i)).apply ((Op.ins p x i).apply s) := by
  cases b with
  | ins q y j => simp only [T]; split <;> exact mem_insAt_of_mem _ _ _ (mem_insAt x p s)
  | del q =>
    simp only [T]; split
    · exact mem_delAt _ p _ (getElem?_insAt x p s ha) (by omega)
    · exact mem_delAt _ p _ (getElem?_insAt x p s ha) (by omega)
  | nop => exact mem_insAt x p s

theorem insert_kept' (b : Op) (s : List Char) (p : Nat) (x : Char) (i : Nat) :
    x ∈ (T (.ins p x i) b).apply (b.apply s) := by
  cases b with
  | ins q y j => simp only [T]; split <;> exact mem_insAt x _ _
  | del q => simp only [T]; split <;> exact mem_insAt x _ _
  | nop => exact mem_insAt x _ _

theorem delete_aimed (a : Op) (s : List Char) (q : Nat) (ha : a.valid s) :
    (T (.del q) a = .nop ∧ a = .del q) ∨ (T (.del q) a).target (a.apply s) = (Op.del q).target s := by
  cases a with
  | ins p y j =>
    simp only [Op.valid] at ha
    right; simp only [T]; split
    · exact getElem?_insAt_ge y s p q (by omega)
    · exact getElem?_insAt_lt y s p q (by omega) ha
  | del p =>
    by_cases h : p = q
    · subst h; left; simp [T]
    · right; simp only [T]; split
      · exact getElem?_delAt_gt s p q (by omega)
      · exact getElem?_delAt_lt s p q (by omega)
  | nop => right; rfl`;

  add("05-preserving.chalk", "Preserving content", "Converging is not keeping what people did: every character either edit inserts is in the result, and a delete removes only a character of its own text, proved for the course's transform; a rule that drops an insert inside a deleted range, which converges and fails the theorem; and the RGA's tombstones, which keep it by construction.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Preserving content");
    md(r`
> [!goal]
> State what it means for a transform to keep what people did, prove it for the course's transform, and see a transform that converges and does not.
`);
    md(r`TP1 says the two sites end with the same text. It says nothing about which text. A transform that turned every edit into ‹nop› would satisfy it: both sites keep the old text, and agree. [Last writer wins](#course=crdt&lesson=5) made the same point about registers: converging is not the same as keeping what users did. That needs a second property, about content.`);
    md(r`
> [!definition] Preservation
> A transform **preserves content** when, for any two concurrent edits on one text:
> 1. every character either edit inserts is in the result;
> 2. a delete, rewritten past the other edit, removes the character it removed in its own text, or nothing if the other edit removed that character already: it never removes a character the other edit inserted.
`);
    lean(collabCore("Preserve", r`/-- What a delete removes: the character at its place, in the text it is applied to. -/
def Op.target : Op → List Char → Option Char
  | .del p, s => s[p]?
  | _, _ => none`));
    md(r`The proofs are inductions on the text, about what stands where after an insert or a delete:`);
    lean(`namespace Preserve

${PRESERVE_LEMMAS}

end Preserve`.replace(/‹|›/g, "`"));
    md(r`Now the two halves of preservation. An insert is never lost, whichever edit it met: rewritten past anything, it is still an insert of its character (‹insert_kept'›), and the other edit, rewritten past it, never deletes the place it occupies (‹insert_kept›). A delete stays aimed (‹delete_aimed›).`);
    lean(`namespace Preserve

/-- An edit that makes sense on a text: an insert at one of its places, a delete of one of its characters. -/
def Op.valid : Op → List Char → Prop
  | .ins p _ _, s => p ≤ s.length
  | .del p, s => p < s.length
  | .nop, _ => True

${PRESERVE_THMS}

end Preserve`.replace(/‹|›/g, "`"));
    md(r`
> [!note] What "the character" means
> ‹x ∈ result› says a character equal to x is in the result. If the text already held an x, that is weaker than "the x that was typed". The proof is stronger than the statement: it follows the inserted x to its place (‹getElem?_insAt›) and shows the other edit's delete lands elsewhere. Give characters ids, as the RGA does, and the statement says what the proof shows.
`);
    sec("A rule that drops an edit");
    md(r`With deletes of a whole range, a tempting rule is: an insert inside a range someone deleted concurrently is dropped, and the delete grows to swallow it, so both sites agree. Take "abcd", an insert of x at 2 (between b and c) and, concurrently, a delete of the two characters from 1 ("bc"):`);
    lean(`namespace Preserve

/-- Range edits: insert a character, delete ‹n› characters from ‹p›. -/
inductive ROp where
  | ins (p : Nat) (x : Char)
  | delr (p n : Nat)
  | nop
  deriving Repr, DecidableEq

def ROp.apply : ROp → List Char → List Char
  | .ins p x, s => insAt p x s
  | .delr p n, s => s.take p ++ s.drop (p + n)
  | .nop, s => s

def runR (os : List ROp) (t : String) : String := String.ofList (os.foldl (fun s o => o.apply s) t.toList)

def a : ROp := .ins 2 'x'
def b : ROp := .delr 1 2

-- the dropping rule: the insert becomes nothing, the delete grows by one
#eval (runR [a, .delr 1 3] "abcd", runR [b, .nop] "abcd")
-- a preserving rule: the insert lands where the range was, the delete is split around it
#eval (runR [a, .delr 1 1, .delr 2 1] "abcd", runR [b, .ins 1 'x'] "abcd")

theorem dropping_converges : runR [a, .delr 1 3] "abcd" = runR [b, .nop] "abcd" := by decide
theorem dropping_loses : 'x' ∉ (runR [a, .delr 1 3] "abcd").toList := by decide

end Preserve`);
    md(r`The dropping rule converges, "ad" at both sites, and loses the x: it fails half 1 of preservation. Nothing in TP1 notices. The preserving rule keeps the x where the range was, "axd", at the price of a delete split in two: a rewritten edit is no longer always one edit.`);
    md(r`
> [!mistake]
> "Both sites agree" is the test that convergence checks pass, and a rule can pass it by throwing work away. The person who typed x sees it vanish, with no conflict reported. Test content as well as agreement: the course's capstone checks both on every small case.
`);
    sec("The RGA keeps it by construction");
    md(r`In [Collaborative text](#course=crdt&lesson=10&app=1)'s RGA, an insert names the character it follows, by id, and a delete only sets a tombstone: the deleted character stays in the state. So an insert after a character someone deleted still has its place:`);
    m(`replicas(rga; a, b
  a: ins a at 0
  a: ins b at 1
  a: ins c at 2
  a -> b
  a: del 1
  b: ins x at 2
  a -> b
  b -> a
)`, { work: true });
    md(r`The x went after b@2a, which ‹a› had deleted; the tombstone kept its place, and both read "axc". Preservation there is a property of the data, not of a transform: nothing is ever removed from the state, only hidden. The transform has to earn it case by case, which is what the theorems above do.`);
    sec("Exercises");
    ex(`replicas(rga; a, b
  a: ins o at 0
  a: ins k at 1
  a -> b
  a: del 0
  a: del 0
  b: ins s at 2
  a -> b
  b -> a
)`, r`Alice deletes all of "ok" while Bob types an s after the k. What does each replica read? Answer as the cell would, ‹{a↦…, b↦…}›.`, [r`The s goes after the k by id; the k is a tombstone, not gone.`], { hide: true });
    lx(r`theorem Preserve.dropping_loses_y : 'y' ∉ (Preserve.runR [.ins 3 'y', .delr 0 5] "abcd").toList := by`, r`The dropping rule again: on "abcd", y is typed at 3 while all four characters are deleted, and the delete grows to five. Prove that y is lost.`, r`  decide`, [r`A fixed text and fixed edits: ‹decide› computes it.`]);
    md(r`
> [!summary]
> TP1 is agreement; preservation is keeping what people did: every inserted character is in the result, and a rewritten delete removes the character it meant or nothing. Both are proved here for the course's transform, by induction on the text. A rule that drops an insert inside a concurrently deleted range converges and loses the insert. The RGA keeps content by never removing anything from its state.
`);
    md(r`The server's log is where every edit ends up. Next: the log as the state itself, and as the record of what was done.`);
  });

  /** Lesson 6's edits, as the log keeps them: a delete records its character, so that it can be undone. */
  const LOG_CORE = r`/-- Insert ‹x› at position ‹p›. -/
def insAt : Nat → Char → List Char → List Char
  | 0, x, s => x :: s
  | _ + 1, x, [] => [x]
  | p + 1, x, y :: s => y :: insAt p x s

/-- Delete the character at position ‹p›. -/
def delAt : Nat → List Char → List Char
  | _, [] => []
  | 0, _ :: s => s
  | p + 1, y :: s => y :: delAt p s

/-- An edit as the log keeps it. A delete records the character it removed, so that it can be undone. -/
inductive Op where
  | ins (p : Nat) (x : Char) (site : Nat)
  | del (p : Nat) (x : Char)
  | nop
  deriving Repr, DecidableEq

def Op.apply : Op → List Char → List Char
  | .ins p x _, s => insAt p x s
  | .del p _, s => delAt p s
  | .nop, s => s

/-- The course's transform, for these edits. -/
def T : Op → Op → Op
  | .ins p x i, .ins q _ j => if q < p ∨ (q = p ∧ j < i) then .ins (p + 1) x i else .ins p x i
  | .ins p x i, .del q _ => if q < p then .ins (p - 1) x i else .ins p x i
  | .del p x, .ins q _ _ => if q ≤ p then .del (p + 1) x else .del p x
  | .del p x, .del q _ => if q < p then .del (p - 1) x else if q = p then .nop else .del p x
  | a, .nop => a
  | .nop, _ => .nop

/-- The inverse of an edit: an insert undone by deleting its character, a delete by putting the character back. -/
def Op.inv : Op → Op
  | .ins p x _ => .del p x
  | .del p x => .ins p x 0
  | .nop => .nop`;
  /** IP1's proof: an edit's inverse undoes it, on a text the edit fits. */
  const LOG_INV = r`theorem delAt_insAt (x : Char) : ∀ (p : Nat) (s : List Char), p ≤ s.length → delAt p (insAt p x s) = s
  | 0, s, _ => rfl
  | _ + 1, [], h => by simp at h
  | p + 1, y :: s, h => by simp only [insAt, delAt]; rw [delAt_insAt x p s (by simp at h; omega)]

theorem insAt_delAt (x : Char) : ∀ (p : Nat) (s : List Char), s[p]? = some x → insAt p x (delAt p s) = s
  | _, [], h => by simp at h
  | 0, y :: s, h => by simp at h; subst h; rfl
  | p + 1, y :: s, h => by simp only [delAt, insAt]; rw [insAt_delAt x p s (by simpa using h)]

/-- What makes an edit undoable: an insert within the text, a delete that names the character it removes. -/
def Op.fits : Op → List Char → Prop
  | .ins p _ _, s => p ≤ s.length
  | .del p x, s => s[p]? = some x
  | .nop, _ => True

theorem inv_apply (o : Op) (s : List Char) (h : o.fits s) : o.inv.apply (o.apply s) = s := by
  cases o with
  | ins p x _ => exact delAt_insAt x p s h
  | del p x => exact insAt_delAt x p s h
  | nop => rfl`;

  add("06-log.chalk", "The op log as state and audit", "The document as a fold of the log; snapshots and compaction, with the theorem that folding from a snapshot gives the same document; each edit kept as sent and as applied, so that every merge can be audited and undone; and views for readers that want the text.", ({ sec, md, m, ex, lean, lx }) => {
    sec("The op log as state and audit");
    md(r`
> [!goal]
> Treat the log as the document's state, prove that a snapshot can stand in for its prefix, and keep enough in each entry to check and to undo what the server did.
`);
    md(r`Lesson 1's server kept a log and nothing else. The text at version $v$ is the first $v$ edits applied in turn: a **fold**, as in [Multisets, folds and the main theorem](#course=crdt&lesson=7). There, the fold was of a join, and order, grouping and repeats did not matter, which is what let replicas apply updates as they came. A fold of edits is lesson 3's monoid: grouping does not matter, order and repeats do, so the log fixes both.`);
    m("let W = op({id, x, y}; [id, x, y; x, x, y; y, x, y])");
    m("fold(W; x, y)");
    m("fold(W; y, x)");
    lean(`namespace OpLog

${LOG_CORE}

/-- The document is the log, folded: each edit applied in turn to what the ones before it made. -/
def state (log : List Op) (s₀ : List Char) : List Char := log.foldl (fun s o => o.apply s) s₀

end OpLog`.replace(/‹|›/g, "`"));
    sec("Snapshots and compaction");
    md(r`A log grows for ever, and a reader that wants version 10,000 should not replay 10,000 edits. Keep a **snapshot**: the text at some version $k$. Then the text at any later version is the snapshot with the edits after $k$ applied. The edits before $k$ can then be **compacted**, archived or dropped, as far as reading goes:`);
    lean(`namespace OpLog

/-- A snapshot at ‹k›, then the rest of the log: the same document. -/
theorem snapshot (log : List Op) (s₀ : List Char) (k : Nat) :
    state (log.drop k) (state (log.take k) s₀) = state log s₀ := by
  simp only [state, ← List.foldl_append, List.take_append_drop]

end OpLog`.replace(/‹|›/g, "`"));
    md(r`
> [!mistake]
> Compaction is safe for reading, not for rebasing. A client whose base is older than the snapshot needs the edits after its base to rebase its batch past (lesson 1), and those are the ones compaction removed. A server that compacts must keep the log back to the oldest base it will accept, and tell a client with an older one to reload.
`);
    sec("As sent, and as applied");
    md(r`The server rewrites every batch before appending it, so the log's edits are not the ones anyone typed. Keep both in each entry: the edit **as sent**, with its base version, and the edit **as applied**. Then anyone can **audit** a merge by redoing it: rebase the sent edit past the applied edits after its base, and compare.`);
    lean(`namespace OpLog

/-- An edit sent against an older version, rewritten past everything committed since. -/
def rebase (o : Op) (since : List Op) : Op := since.foldl T o

/-- What the log keeps of a commit: the edit as its author sent it, against which version, and as it was applied. -/
structure Entry where
  base : Nat
  sent : Op
  applied : Op
  deriving Repr

/-- An entry is right when its applied edit is its sent edit rebased past the entries after its base. -/
def Entry.check (prior : List Entry) (e : Entry) : Bool :=
  e.applied == rebase e.sent ((prior.drop e.base).map (·.applied))

/-- The server's commit: rebase, then append, keeping both forms. -/
def commit (log : List Entry) (base : Nat) (sent : Op) : List Entry :=
  log ++ [⟨base, sent, rebase sent ((log.drop base).map (·.applied))⟩]

/-- An audit replays the log, checking each entry against the ones before it. -/
def auditFrom : List Entry → List Entry → Bool
  | _, [] => true
  | prior, e :: rest => e.check prior && auditFrom (prior ++ [e]) rest

def audit (log : List Entry) : Bool := auditFrom [] log

theorem auditFrom_append (e : Entry) : ∀ (prior rest : List Entry),
    auditFrom prior (rest ++ [e]) = (auditFrom prior rest && e.check (prior ++ rest))
  | prior, [] => by simp [auditFrom]
  | prior, d :: rest => by
    simp only [List.cons_append, auditFrom, auditFrom_append e (prior ++ [d]) rest, Bool.and_assoc,
      List.append_assoc, List.nil_append]

/-- A log the server built by commits passes the audit. -/
theorem audit_commit (log : List Entry) (base : Nat) (sent : Op) (h : audit log = true) :
    audit (commit log base sent) = true := by
  simp [audit, commit, auditFrom_append, Entry.check] at *
  exact h

/-- Two commits against version 0, the second rebased past the first; then the same log with its second entry altered. -/
def good : List Entry := commit (commit [] 0 (.ins 0 'x' 1)) 0 (.del 1 'b')
def bad : List Entry := good.take 1 ++ (good.drop 1).map fun e => { e with applied := .del 1 'b' }

#eval good
#eval (audit good, audit bad)

end OpLog`.replace(/‹|›/g, "`"));
    md(r`On "abc", the first commit makes "xabc". The altered entry deletes position 1, which is now the a, not the b its author meant; the audit catches it. An audit is a check of the server by anyone with the log, and it needs both forms; the applied edits alone say what happened, not whether it should have.`);
    sec("Undoing");
    md(r`A delete that records the character it removed can be undone: put the character back. With both forms kept, any entry can be reversed, and lesson 5's preservation says what reversing has to bring back.`);
    lean(`namespace OpLog

${LOG_INV}

end OpLog`.replace(/‹|›/g, "`"));
    md(r`Undoing the last edit is applying its inverse. Undoing an edit from further back means rewriting its inverse past everything committed since, which needs more of the transform than TP1: [Selective undo](#course=collab&lesson=6&app=1), an optional notebook beside this lesson, checks how much more.`);
    sec("Views for readers");
    md(r`Most readers want the text, not the log: a search index, a preview, an export. Keep a **materialized view**, the text at the head, and update it on every commit by applying the new entry. It is the fold kept up to date, so it is right as long as every commit updates it once (the exercise below), and it can be rebuilt from a snapshot and the log whenever it is in doubt.`);
    sec("Exercises");
    ex("fold(W; x, id, y, id)", r`A log of overwrites on one character: ‹x›, then nothing, then ‹y›, then nothing. Fold it with ‹W›.`, [r`‹id› changes nothing; the last overwrite stands.`]);
    lx(r`theorem OpLog.state_append (log : List OpLog.Op) (o : OpLog.Op) (s₀ : List Char) :
    OpLog.state (log ++ [o]) s₀ = o.apply (OpLog.state log s₀) := by`, r`Prove that the view updated by one commit is the fold of the longer log: appending an edit to the log is applying it to the text.`, r`  simp [OpLog.state, List.foldl_append]`, [r`Unfold ‹state›; ‹List.foldl_append› splits the fold over the two parts.`]);
    md(r`
> [!summary]
> The document is the log, folded, and since edits form a monoid and not a semilattice, the log's order is part of the state. A snapshot at $k$ followed by the rest of the log gives the same text (‹snapshot›), so readers need not replay everything, though rebasing still needs the log back to the oldest base. Keeping each edit as sent, with its base, and as applied lets anyone audit a merge, and a delete that records its character can be undone. A view is the fold kept up to date.
`);
    md(r`The log stores edits on plain text. A real document has more than text in it, and the next lesson asks how to store that without losing any of it.`);
  });

  app("06a-selective-undo.chalk", "Selective undo", "Undoing an edit that is not the last: its inverse rewritten past what came after, the three inverse properties that makes it sound, the one this transform has (IP1, proved), and the two it lacks (IP2 and IP3), with every failing pair on a small text.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Selective undo");
    md(r`
> [!goal]
> Undo one person's edit while later edits stay, and find out which properties of the transform that needs and which this course's transform has.
`);
    md(r`An application of lesson 6, outside the course's order. In a shared document, "undo" should undo *my* last edit, even if others have edited since. That edit $a$ is somewhere back in the log, followed by edits $b_1, \ldots, b_n$. Its inverse $\bar a$ was made for the text just after $a$; to apply it now, rewrite it past $b_1, \ldots, b_n$, as a late batch is rebased.`);
    md(r`
> [!definition] The inverse properties
> Three properties of a transform are known in the literature on undo in operational transformation as **IP1**, **IP2** and **IP3**:
> - **IP1**: an edit followed by its inverse changes nothing: $\bar a(a(s)) = s$.
> - **IP2**: rewriting $c$ past $a$ and then past $\bar a$ gives $c$ back: $T(T(c, a), \bar a) = c$.
> - **IP3**: the inverse of $a$, rewritten past $T(b, a)$, is the inverse of $T(a, b)$: $T(\bar a, T(b, a)) = \overline{T(a, b)}$.
`);
    md(r`IP1 says the inverse is an inverse. IP2 says an edit and its undo, both in the history, cancel for anything rewritten past them. IP3 says that undoing $a$ after $b$ is the same as undoing the form of $a$ that $b$'s site saw.`);
    lean(`namespace Undo

${LOG_CORE}

${LOG_INV}

/-- IP2 for two edits. -/
def ip2 (c a : Op) : Bool := T (T c a) a.inv == c

/-- IP3 for two edits. -/
def ip3 (a b : Op) : Bool := T a.inv (T b a) == (T a b).inv

/-- Every edit a site can make on ‹s›: an insert at each place, a delete of each character. -/
def edits (s : List Char) (c : Char) (site : Nat) : List Op :=
  (List.range (s.length + 1)).map (fun p => .ins p c site) ++ (List.range s.length).map (fun p => .del p (s.getD p ' '))

def abc : List Char := "abc".toList

/-- The pairs on "abc" for which a property fails. -/
def failures (prop : Op → Op → Bool) : List (Op × Op) :=
  (edits abc 'x' 1).flatMap fun c => (edits abc 'y' 2).filterMap fun a => if prop c a then none else some (c, a)

#eval failures ip2
#eval failures ip3
#eval ((failures ip2).length, (failures ip3).length)

end Undo`.replace(/‹|›/g, "`"));
    md(r`IP1 is proved (‹inv_apply›). IP2 and IP3 each fail on 6 of the 49 pairs, and the failures have two causes:

- **A delete met a delete of the same character.** $T(c, a)$ is ‹nop›, and ‹nop› remembers nothing: rewritten past the undo, it stays ‹nop›, so the undo brings the character back and $c$'s delete is lost.
- **An insert sat where a deleted character was.** The undo puts the character back at the same place, a tie with the insert, and the tie-break by site need not put them back in their old order.

So "rewrite the inverse forward" is right for most pairs and wrong for exactly these. Transforms built for undo keep more information than ‹nop› does, for instance by not removing deleted characters at all: the RGA's tombstones again.`);
    sec("Exercises");
    lx(r`example : Undo.ip2 (.del 1 'b') (.del 1 'b') = false := by`, r`Prove the first cause: two concurrent deletes of the b, then the undo of one of them, fail IP2.`, r`  decide`, [r`‹T (del 1) (del 1)› is ‹nop›, and ‹nop› rewritten past anything is ‹nop›.`]);
    md(r`
> [!summary]
> Selective undo rewrites an old edit's inverse past the later ones. That is sound when the transform has IP1, IP2 and IP3. The course's transform has IP1, proved, and fails IP2 and IP3 on 6 of 49 pairs on "abc" each, all of them a delete that became ‹nop› or a tie at a restored character.
`);
  });

  add("07-round-trips.chalk", "Lossless round trips", "A document stored as text and annotations and joined back: join after split is the identity, and split after join is too on well-formed pairs; the normalizer this gives is idempotent; and why a normalizer that rewrites every save breaks the client's rebase.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Lossless round trips");
    md(r`
> [!goal]
> Store a formatted document in two parts and get it back exactly; find which stored forms come back unchanged; and see why rewriting what is stored, however tidily, breaks lesson 1's protocol.
`);
    md(r`The log of lessons 1 to 6 edits plain text. An editor's document also has formatting: bold runs, links, comments. A common design stores the two apart, the **text** and a list of **annotations** on it, so that text edits and formatting can be handled (and transformed) separately. The editor holds the document whole, so every save **splits** it and every load **joins** it again.`);
    md(r`
> [!try]
> Splitting and joining should lose nothing. Is "join after split is the identity" enough, or must "split after join" be one too?
`);
    sec("Split and join");
    md(r`A small version: each character is bold or not, and the annotations are the places of the bold characters.`);
    lean(`namespace RoundTrip

/-- A document as the editor holds it: each character with whether it is bold. -/
abbrev Doc := List (Char × Bool)

/-- The places, counting from ‹k›, of the bold characters. -/
def marks : Nat → Doc → List Nat
  | _, [] => []
  | k, (_, b) :: d => if b then k :: marks (k + 1) d else marks (k + 1) d

/-- Store a document as its plain text and the places that are bold. -/
def split (d : Doc) : List Char × List Nat := (d.map (·.1), marks 0 d)

/-- Put each character back with its flag: bold when its place is listed. -/
def flags : Nat → List Char → List Nat → Doc
  | _, [], _ => []
  | k, c :: t, ps => (c, ps.contains k) :: flags (k + 1) t ps

def join (p : List Char × List Nat) : Doc := flags 0 p.1 p.2

#eval split [('a', false), ('b', true), ('c', true)]
#eval join ("abc".toList, [2, 1])
#eval split (join ("abc".toList, [2, 1, 1, 9]))

end RoundTrip`.replace(/‹|›/g, "`"));
    md(r`Joining loses nothing it can show, but the stored form can say one thing several ways: ‹[2, 1]›, ‹[1, 2]› and ‹[2, 1, 1, 9]› all join to the same document, and split gives back only ‹[1, 2]›. So the two directions differ.`);
    lean(`namespace RoundTrip

theorem le_of_mem_marks : ∀ (d : Doc) (k i : Nat), i ∈ marks k d → k ≤ i
  | [], _, _, h => by simp [marks] at h
  | (_, b) :: d, k, i, h => by
    simp only [marks] at h
    split at h
    · rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := le_of_mem_marks d (k + 1) i h; omega
    · have := le_of_mem_marks d (k + 1) i h; omega

theorem flags_marks : ∀ (d : Doc) (k : Nat) (ps : List Nat),
    (∀ i, k ≤ i → (i ∈ ps ↔ i ∈ marks k d)) → flags k (d.map (·.1)) ps = d
  | [], _, _, _ => rfl
  | (c, b) :: d, k, ps, h => by
    simp only [List.map, flags]
    have hk := h k (Nat.le_refl k)
    have hb : ps.contains k = b := by
      cases b
      · simp only [marks] at hk
        have : k ∉ marks (k + 1) d := fun hm => by have := le_of_mem_marks d (k + 1) k hm; omega
        simp [hk, this]
      · simp [marks] at hk; simp [hk]
    rw [hb, flags_marks d (k + 1) ps (fun i hi => by
      rw [h i (by omega)]
      cases b <;> simp [marks] <;> omega)]

/-- Joining what was split gives the document back: ‹split› is a section of ‹join›. -/
theorem join_split (d : Doc) : join (split d) = d :=
  flags_marks d 0 (marks 0 d) (fun _ _ => Iff.rfl)

theorem map_flags : ∀ (t : List Char) (k : Nat) (ps : List Nat), (flags k t ps).map (·.1) = t
  | [], _, _ => rfl
  | c :: t, k, ps => by simp [flags, map_flags t (k + 1) ps]

theorem marks_flags : ∀ (t : List Char) (k : Nat) (ps : List Nat),
    marks k (flags k t ps) = (List.range' k t.length).filter (ps.contains ·)
  | [], _, _ => rfl
  | c :: t, k, ps => by
    simp only [flags, marks, List.length_cons, List.range'_succ, List.filter_cons, marks_flags t (k + 1) ps]

/-- A pair is well formed when its places are each a place in the text, listed once, in order. -/
def WellFormed (p : List Char × List Nat) : Prop := (List.range p.1.length).filter (p.2.contains ·) = p.2

instance (p : List Char × List Nat) : Decidable (WellFormed p) := inferInstanceAs (Decidable (_ = _))

/-- On well-formed pairs, splitting what was joined gives the pair back. -/
theorem split_join (p : List Char × List Nat) (h : WellFormed p) : split (join p) = p := by
  rcases p with ⟨t, ps⟩
  simp only [split, join, map_flags, marks_flags]
  simp only [WellFormed, List.range_eq_range'] at h
  rw [h]

end RoundTrip`.replace(/‹|›/g, "`"));
    md(r`
> [!definition] Section and retraction
> Maps $s : A \to B$ and $j : B \to A$ with $j \circ s = \mathrm{id}_A$: $s$ is a **section** of $j$, and $j$ a **retraction** of $s$. Here $A$ is documents, $B$ is stored pairs, $s$ is ‹split› and $j$ is ‹join›. Then $s \circ j$ is the identity exactly on the image of $s$: the well-formed pairs.
`);
    sec("The normalizer");
    md(r`$s \circ j$, join then split, sends any stored pair to the well-formed one that means the same document: it sorts the places, drops repeats, and drops places past the text. It is idempotent for a reason that has nothing to do with lists: $s \circ j \circ s \circ j = s \circ (j \circ s) \circ j = s \circ j$.`);
    lean(`namespace RoundTrip

/-- For any section ‹s› of ‹j›, ‹s ∘ j› is idempotent… -/
theorem idem_of_section {A B : Type} (s : A → B) (j : B → A) (h : ∀ a, j (s a) = a) (b : B) :
    s (j (s (j b))) = s (j b) := by rw [h]

/-- …and what it fixes is exactly what ‹s› can produce. -/
theorem fixed_iff_image {A B : Type} (s : A → B) (j : B → A) (h : ∀ a, j (s a) = a) (b : B) :
    s (j b) = b ↔ ∃ a, s a = b :=
  ⟨fun hb => ⟨j b, hb⟩, fun ⟨a, ha⟩ => by rw [← ha, h]⟩

/-- The normalizer: join, then split. -/
def norm (p : List Char × List Nat) : List Char × List Nat := split (join p)

theorem norm_idem (p : List Char × List Nat) : norm (norm p) = norm p :=
  idem_of_section split join join_split p

#eval norm ("abc".toList, [2, 0, 0, 7])

end RoundTrip`.replace(/‹|›/g, "`"));
    md(r`
> [!note] Not a closure operator
> [Galois connections and closure operators](#course=order-lattices&lesson=10) made closure operators from Galois connections: extensive, monotone and idempotent, with the closed elements as fixed points. ‹norm› shares only idempotence, and its fixed points are the well-formed pairs, as the closed elements were there. There is no natural order in which it is extensive: it drops repeated places as well as sorting them. It is an idempotent from a section–retraction pair, and the resemblance stops there.
`);
    sec("A normalizer that rewrites saves");
    md(r`Suppose the server normalizes the *text* on every save, say by squeezing runs of spaces into one. That is idempotent too, and it breaks the protocol. A client has version 3, "a  b" with two spaces, and types x after the second space, at 3: typed against its base, version 3. But the server stored version 3 squeezed, "a b":`);
    lean(`namespace RoundTrip

def insAt : Nat → Char → List Char → List Char
  | 0, x, s => x :: s
  | _ + 1, x, [] => [x]
  | p + 1, x, y :: s => y :: insAt p x s

/-- Squeeze runs of spaces into one: drop a space that follows a space. -/
def squeezeAfter (space : Bool) : List Char → List Char
  | [] => []
  | c :: s => if c == ' ' && space then squeezeAfter true s else c :: squeezeAfter (c == ' ') s

def squeeze (s : List Char) : List Char := squeezeAfter false s

#eval String.ofList (insAt 3 'x' "a  b".toList)            -- what the client typed
#eval String.ofList (insAt 3 'x' (squeeze "a  b".toList))  -- what the server makes of it

end RoundTrip`);
    md(r`The client meant "a  xb" and the server made "a bx": the client's positions count a space the server no longer has. Rebasing (lesson 1) assumes that version 3 is the same text at the client and at the server, and the normalizer made it two texts with one version. The client will apply its own x at 3 and the server's broadcasts after that, and the two texts will never meet.`);
    md(r`
> [!mistake]
> A normalizer may run on read (a view, lesson 6), or as an edit of its own committed through the log, which every client then rebases past like any other. It must not rewrite a version in place. ‹norm› above passes the test because, on everything the editor produces, it is the identity: ‹split_join›.
`);
    sec("Exercises");
    lx(r`theorem RoundTrip.norm_wf (p : List Char × List Nat) (h : RoundTrip.WellFormed p) : RoundTrip.norm p = p := by`, r`Prove that the normalizer leaves a well-formed pair alone, so a save of what the editor produced is stored as it is.`, r`  exact RoundTrip.split_join p h`, [r`‹norm› is ‹split (join p)›, and one theorem above says what that is on a well-formed pair.`]);
    lx(r`example : RoundTrip.squeeze (RoundTrip.squeeze "a   b".toList) = RoundTrip.squeeze "a   b".toList := by`, r`The squeezing normalizer is idempotent too, at least here. Prove it for "a   b" (three spaces): idempotence is not what makes a normalizer safe.`, r`  decide`, [r`A fixed text: ‹decide› computes both sides.`]);
    md(r`
> [!summary]
> Split a document into text and annotations and join it back: ‹join ∘ split = id› for every document, and ‹split ∘ join = id› for well-formed pairs, a section and its retraction. ‹split ∘ join› is then an idempotent normalizer that fixes exactly the well-formed pairs. A normalizer that rewrites stored versions, however idempotent, makes the server's version $v$ differ from the client's, and rebasing against the client's base goes wrong; normalize on read, or as an edit in the log.
`);
    md(r`The course has proved its pieces separately. The capstone puts the transform's proofs in one place, and asks what they say about the code that ships.`);
  });

  add("08-capstone.chalk", "Capstone: proofs and shipped code", "The course's transform as a Lean reference: TP1 proved for every text, preservation, and an exhaustive check of every small case; what the proofs cover and what they do not; a port tested against the reference; and the caveats of running Lean's own compiled code in a browser.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Capstone: proofs and shipped code");
    md(r`
> [!goal]
> Put the transform's proofs in one place, say exactly what they guarantee about a running editor, and connect them to the code that ships.
`);
    md(r`An editor ships in the languages its clients and servers are written in, not in Lean. So the Lean is a **reference**: a definition small enough to read, with theorems about it, against which the shipped code is tested. This lesson assembles it: the transform of lessons 1 to 5, TP1 for every text, preservation, and an exhaustive check.`);
    sec("The reference");
    lean(collabCore("Reference"));
    md(r`
> [!try]
> [Collaborative text](#course=crdt&lesson=10&app=1) checked TP1 on 49 pairs and said the proof for every text "is the same case split, with lemmas". Which lemmas does the case split need?
`);
    md(r`One per way two edits can be reordered: two inserts, an insert and a delete either way round, two deletes. Each is an induction on the text, and needs the edits to make sense on it (an insert at most at the end, a delete of a character that is there): a delete past the end does nothing, and then the positions no longer line up.`);
    lean(`namespace Reference

theorem delAt_nil (p : Nat) : delAt p [] = [] := by cases p <;> rfl

theorem ins_ins {y x : Char} : ∀ (s : List Char) (p q : Nat), q ≤ p → p ≤ s.length →
    insAt q y (insAt p x s) = insAt (p + 1) x (insAt q y s)
  | [], p, q, h1, h2 => by
    have hp : p = 0 := by simp at h2; omega
    have hq : q = 0 := by omega
    subst hp; subst hq; rfl
  | z :: s, p, 0, _, _ => by cases p <;> rfl
  | z :: s, p + 1, q + 1, h1, h2 => by
    simp only [insAt]
    rw [ins_ins s p q (by omega) (by simp at h2; omega)]
  | z :: s, 0, q + 1, h1, _ => by omega

theorem del_ins {x : Char} : ∀ (s : List Char) (p q : Nat), q < p → p ≤ s.length →
    delAt q (insAt p x s) = insAt (p - 1) x (delAt q s)
  | [], p, q, h1, h2 => by simp at h2; omega
  | z :: s, p + 1, 0, _, _ => by cases p <;> rfl
  | z :: s, p + 1, q + 1, h1, h2 => by
    simp only [insAt, delAt]
    rw [del_ins s p q (by omega) (by simp at h2; omega)]
    cases p with
    | zero => omega
    | succ p => rfl
  | z :: s, 0, q, h1, _ => by omega

theorem del_ins' {x : Char} : ∀ (s : List Char) (p q : Nat), p ≤ q → q < s.length →
    delAt (q + 1) (insAt p x s) = insAt p x (delAt q s)
  | [], p, q, _, h2 => by simp at h2
  | z :: s, 0, q, _, _ => rfl
  | z :: s, p + 1, q + 1, h1, h2 => by
    simp only [insAt, delAt]
    rw [del_ins' s p q (by omega) (by simp at h2; omega)]
  | z :: s, p + 1, 0, h1, _ => by omega

theorem del_del : ∀ (s : List Char) (p q : Nat), q < p →
    delAt q (delAt p s) = delAt (p - 1) (delAt q s)
  | [], p, q, _ => by simp only [delAt_nil]
  | z :: s, p + 1, 0, _ => by cases s <;> cases p <;> rfl
  | z :: s, p + 1, q + 1, h => by
    simp only [delAt]
    rw [del_del s p q (by omega)]
    cases p with
    | zero => omega
    | succ p => rfl
  | z :: s, 0, q, h => by omega

/-- An edit that makes sense on a text: an insert at one of its places, a delete of one of its characters. -/
def Op.valid : Op → List Char → Prop
  | .ins p _ _, s => p ≤ s.length
  | .del p, s => p < s.length
  | .nop, _ => True

/-- Two inserts come from different sites: the tie-break needs it. -/
def Op.apart : Op → Op → Prop
  | .ins _ _ i, .ins _ _ j => i ≠ j
  | _, _ => True

/-- TP1, for every text and every two valid edits from different sites. -/
theorem tp1 : ∀ (a b : Op) (s : List Char), a.valid s → b.valid s → a.apart b →
    (T b a).apply (a.apply s) = (T a b).apply (b.apply s)
  | .ins p x i, .ins q y j, s, ha, hb, hab => by
    simp only [Op.valid, Op.apart] at ha hb hab
    by_cases h : q < p ∨ (q = p ∧ j < i)
    · have h' : ¬(p < q ∨ (p = q ∧ i < j)) := by omega
      simp only [T, h, h', ite_true, ite_false, Op.apply]
      exact ins_ins s p q (by omega) ha
    · have h' : p < q ∨ (p = q ∧ i < j) := by omega
      simp only [T, h, h', ite_true, ite_false, Op.apply]
      exact (ins_ins s q p (by omega) hb).symm
  | .ins p x i, .del q, s, ha, hb, _ => by
    simp only [Op.valid] at ha hb
    by_cases h : q < p
    · have h' : ¬(p ≤ q) := by omega
      simp only [T, h, h', ite_true, ite_false, Op.apply]
      exact del_ins s p q h ha
    · have h' : p ≤ q := by omega
      simp only [T, h, h', ite_true, ite_false, Op.apply]
      exact del_ins' s p q h' hb
  | .del p, .ins q y j, s, ha, hb, _ => by
    simp only [Op.valid] at ha hb
    by_cases h : q ≤ p
    · have h' : ¬(p < q) := by omega
      simp only [T, h, h', ite_true, ite_false, Op.apply]
      exact (del_ins' s q p h ha).symm
    · have h' : p < q := by omega
      simp only [T, h, h', ite_true, ite_false, Op.apply]
      exact (del_ins s q p h' hb).symm
  | .del p, .del q, s, ha, hb, _ => by
    by_cases h : q < p
    · have h1 : ¬(p < q) := by omega
      have h2 : ¬(p = q) := by omega
      simp only [T, h, h1, h2, ite_true, ite_false, Op.apply]
      exact del_del s p q h
    · by_cases he : q = p
      · subst he; simp [T, Op.apply]
      · have h' : p < q := by omega
        have he' : ¬(p = q) := by omega
        simp only [T, h, he, h', he', ite_true, ite_false, Op.apply]
        exact (del_del s q p h').symm
  | .ins p x i, .nop, s, _, _, _ => rfl
  | .del p, .nop, s, _, _, _ => rfl
  | .nop, .ins q y j, s, _, _, _ => rfl
  | .nop, .del q, s, _, _, _ => rfl
  | .nop, .nop, s, _, _, _ => rfl

end Reference`.replace(/‹|›/g, "`"));
    md(r`Lesson 1's ‹tiling› asks for TP1 for every pair of edits on every state; ‹tp1› asks that the edits make sense on the text and that two inserts come from different sites. Joining the two needs one more fact, that rewriting keeps edits valid (the exercise below is a piece of it), and a version of ‹tiling› that carries it along the grid. That is not written out here. Preservation is lesson 5's, stated again for the reference:`);
    lean(`namespace Reference

/-- What a delete removes: the character at its place, in the text it is applied to. -/
def Op.target : Op → List Char → Option Char
  | .del p, s => s[p]?
  | _, _ => none

${PRESERVE_LEMMAS.replace(/theorem delAt_nil[^\n]*\n\n/, "")}

${PRESERVE_THMS}

end Reference`.replace(/‹|›/g, "`"));
    sec("Every small case");
    md(r`The theorems are for every text. A check of every small case is still worth having: it is what a port is tested against, and it tests the statements themselves, which a proof cannot (a theorem with a hypothesis that is never true proves nothing). Every text over a and b of up to three characters, every pair of edits on it, with x and y as the inserted characters: TP1, and both inserts in the result.`);
    lean(`namespace Reference

/-- Every text over a and b of ‹n› characters. -/
def texts : Nat → List (List Char)
  | 0 => [[]]
  | n + 1 => (texts n).flatMap fun t => ['a' :: t, 'b' :: t]

/-- Every edit a site can make on a text of length ‹n›, inserting ‹x›. -/
def edits (n : Nat) (x : Char) (site : Nat) : List Op :=
  (List.range (n + 1)).map (fun p => .ins p x site) ++ (List.range n).map .del

/-- One case: TP1, and the inserts of both sides in the result. -/
def case (a b : Op) (s : List Char) : Bool :=
  (T b a).apply (a.apply s) == (T a b).apply (b.apply s)
    && (match a with | .ins _ x _ => ((T b a).apply (a.apply s)).contains x | _ => true)
    && (match b with | .ins _ y _ => ((T b a).apply (a.apply s)).contains y | _ => true)

def allCases (n : Nat) : Bool :=
  (List.range (n + 1)).all fun k => (texts k).all fun s =>
    (edits k 'x' 1).all fun a => (edits k 'y' 2).all fun b => case a b s

#eval (List.range 4).foldl (fun acc k => acc + (texts k).length * (2 * k + 1) * (2 * k + 1)) 0

theorem small_cases : allCases 3 = true := by decide

end Reference`.replace(/‹|›/g, "`"));
    md(r`511 cases, checked by Lean's kernel. (Inserting x and y, which the texts never contain, makes "in the result" mean "kept".)`);
    sec("What the proofs cover");
    md(r`
> [!note] Covered
> - **The transform**: TP1 for every text and every two valid edits from different sites (‹tp1›), and preservation (‹insert_kept›, ‹insert_kept'›, ‹delete_aimed›).
> - **Rebasing sequences**: any rebase grid closes, given TP1 on every pair (lesson 1, ‹tiling›). For this transform, which has TP1 only for valid edits from different sites, the step from one square to the grid is the one fact left unproved above.
> - **Composition** is a monoid and composing is applying in turn (lesson 3); positions map monotonically (lesson 4); a snapshot stands in for its prefix and an honest server passes the audit (lesson 6); split and join are a section and its retraction (lesson 7).
`);
    md(r`
> [!mistake]
> What is **not** proved, and has to be tested or argued instead:
> - **The protocol.** Versions in order, holding back early broadcasts, acknowledgements, one batch in flight: lesson 1 checked a model of two broadcasts, and lesson 2 a model of two workers; neither is a proof about the code that runs, or about more clients.
> - **The conditional write.** Lesson 2 assumed it is one step. That is the store's promise (linearizability, in [the systems course](#course=systems&lesson=4)), not something the course proves.
> - **The normalizer and the annotations.** Lesson 7 proved the round trip for one small representation (a bold flag per character), not for a real document format; lesson 3's formatting TP1 is per character, not for runs; range deletes (lesson 5) were only computed on examples.
> - **TP2.** It fails for this transform (lesson 2); the protocol is what makes it unnecessary, and a deployment that breaks the one order (lesson 2's diamond) is outside every theorem here.
> - **What a position counts.** Here a character is a Lean ‹Char›, a Unicode code point. An editor in a browser usually counts UTF-16 code units, and people expect grapheme clusters: a port and the reference that disagree on what "position 3" means agree on every test written in ASCII.
`);
    sec("Testing a port against the reference");
    md(r`**Differential testing**: run the reference and the port on the same inputs and compare. The reference can print its cases with their expected results, for the port's test suite to read:`);
    lean(`namespace Reference

def Op.show : Op → String
  | .ins p x i => s!"ins {p} {x} {i}"
  | .del p => s!"del {p}"
  | .nop => "nop"

/-- One line per case: the text, the two edits, and the text both sites must reach. -/
def vectors (n : Nat) : List String :=
  (texts n).flatMap fun s => (edits n 'x' 1).flatMap fun a => (edits n 'y' 2).map fun b =>
    s!"{String.ofList s}|{a.show}|{b.show}|{String.ofList ((T b a).apply (a.apply s))}"

#eval (vectors 2).take 6
#eval (vectors 2).length

end Reference`.replace(/‹|›/g, "`"));
    md(`A port, here in TypeScript, then reads the lines and checks each, both orders:

${FENCE}ts
type Op = { ins: [number, string, number] } | { del: number } | "nop";
function T(a: Op, b: Op): Op {
  if (b === "nop") return a;
  if (a === "nop") return "nop";
  if ("ins" in a && "ins" in b) {
    const [p, x, i] = a.ins, [q, , j] = b.ins;
    return q < p || (q === p && j < i) ? { ins: [p + 1, x, i] } : a;
  }
  if ("ins" in a && "del" in b) return b.del < a.ins[0] ? { ins: [a.ins[0] - 1, a.ins[1], a.ins[2]] } : a;
  if ("del" in a && "ins" in b) return b.ins[0] <= a.del ? { del: a.del + 1 } : a;
  const p = (a as { del: number }).del, q = (b as { del: number }).del;
  return q < p ? { del: p - 1 } : q === p ? "nop" : a;
}
${FENCE}

The vectors pin the reference's exact behaviour, ties included: a port that breaks a tie the other way passes every convergence test it runs on itself and fails here. For inputs larger than the vectors, generate random texts and edits in the port's test and send them to the reference, compiled as a command-line program, so that the comparison is not limited to the cases written down.`);
    sec("Running the reference itself");
    md(r`Instead of porting, a client could run the reference: Lean compiles to C, and C compiles to WebAssembly with Emscripten. ChalkMath runs its own engine this way (Lean to C to wasm, in a web worker), and Lean itself for its Lean cells; its architecture notes (§1, §2 and §4b) record what that takes. The caveats are concrete:

- **Support.** Lean's "Supported Platforms" page (Lean Language Reference, lean-lang.org/doc/reference/latest/platforms/, as of October 2026) lists Emscripten WebAssembly as **Tier 2**: cross-compiled but not tested by Lean's CI, with releases that "may be silently broken due to the lack of automated testing".
- **The runtime.** Compiled Lean calls Lean's runtime and the compiled code of its standard library, and both must be built for wasm32, with 32-bit pointers; ChalkMath builds them from source (‹npm run wasm›).
- **Stack.** A browser gives a worker thread far less stack than a native thread (Chromium: 500 KB, against the 8 MB Lean's threads have natively), and recursion that is fine natively can run out: ‹insAt› on a long text recurses once per character.
- **What the proof is about.** The theorems are about the Lean definitions. Lean's compiler, the C compiler and Emscripten are trusted, not proved; the compiled code is the reference only as far as they are right, so it is tested against the reference all the same.
`);
    sec("Exercises");
    lx(r`theorem Reference.insAt_length (x : Char) : ∀ (p : Nat) (s : List Char), (Reference.insAt p x s).length = s.length + 1 := by`, r`An insert makes the text one longer. Prove it: it is what lets a rewritten edit stay valid on the longer text.`, r`  intro p s
  induction s generalizing p with
  | nil => cases p <;> rfl
  | cons y s ih =>
    cases p with
    | zero => rfl
    | succ p => simp [Reference.insAt, ih]`, [
      r`Induction on ‹s›, for every ‹p› (‹generalizing p›), then cases on ‹p›.`,
      r`In the ‹succ› case, ‹insAt (p + 1) x (y :: s)› is ‹y :: insAt p x s›: ‹simp [Reference.insAt, ih]›.`,
    ]);
    md(r`
> [!summary]
> The reference transform is proved TP1 for every text and to preserve content, and every small case is checked exhaustively; lesson 1's tiling closes any grid of squares that TP1 closes. The protocol, the store's conditional write, the document format and what a position counts are outside the proofs, and are tested or argued. A port is tested against the reference's vectors and against the reference itself on random inputs. Running the reference compiled to WebAssembly is possible, on a Tier 2 platform, with a runtime built for wasm32 and small stacks, and the compilers are trusted, not proved.
`);
  });
}, {});

// ---------------------------------------------------------------------------------------------------
course("calculus", "Calculus: derivatives and integrals",
  "The slope at a point, found by zooming in; the power, product and chain rules read off pictures; the circle behind cos, sin and e^(it), and the hyperbola behind cosh and sinh; tangent lines and bending; then antiderivatives the engine checks by differentiating, and area as slope run backwards.",
  "Calculus I–II", (add, app) => {

  add("01-rules.chalk", "The rules of differentiation", "The slope at a point, as what secants settle on; the power rule from a growing square, the product rule from a growing rectangle.", ({ sec, md, m, ex, sc }) => {
    sec("The rules of differentiation");
    md(r`
> [!goal]
> Say what the slope of a curve at one point means, and see where the power and product rules come from, well enough to rebuild them.
`);
    md(r`A slope is rise over run, between two points. On a straight line any two points give the same answer; on the graph of $y = x^2$ they do not, since it curves. Yet a speedometer shows one speed at one instant, and a curve looks steeper at some points than at others. What can "the slope at a point" mean, when a slope needs two points?`);
    sec("Zoom in");
    md(r`Magnify the graph of $y = x^2$ around the point $(1, 1)$, held in the middle of the picture. The axes and the graph paper are magnified with it:`);
    sc(r`
clock s from 0 to ln(40)
let z = exp(s)
view -1, 1, -2.2, 2.2
noaxes
U = grid([z, 0; 0, z]) faint color 2
F = grid([z/10, 0; 0, z/10]) faint color 2
H = grid([z/100, 0; 0, z/100]) faint color 2
X = line(-z*i, 1 - z*i) color 6
Y = line(-z, -z + i) color 6
G = graph(z*((1 + x/z)^2 - 1), x, -5, 5) thick color 1
T = graph(2*x, x, -5, 5) dashed color 6
P = point(0) color 1
> show U, F, X, Y, G, P | The curve $y = x^2$ and its axes, on graph paper ruled in units and tenths. The point $(1, 1)$ is in the middle.
> play s to ln(10) in 4s | Zoom in $10$ times, paper and all. The axes run off, the tenths spread out to where the units were, and the bend straightens out.
> show H; play s to ln(40) in 3s | On to $40$ times, with hundredths now in sight. The curve is all but straight.
> show T | What is left looks like a line, of slope $2$: the slope of $x^2$ at $1$.
`);
    md(r`Close up, a smooth curve looks straight, and a straight line has a slope. That slope is the slope at the point. To compute it without a microscope, take two points of the graph and let them close in.`);
    sec("From secant to tangent");
    md(r`The line through two points of the graph, $(x, f(x))$ and $(x + h, f(x + h))$, is a **secant**, and its slope is $\dfrac{f(x + h) - f(x)}{h}$. Take $f(x) = x^2$ at $x = 1$, and leave $h$ a letter: ‹m› is the secant's slope in terms of $h$, ‹L› the secant, and ‹T› the line the zoom showed, through $(1, 1)$ with slope $2$ (‹diff›, below, computes it).`);
    m("let f = x^2");
    m("let m = (subst(f, x, 1 + h) - subst(f, x, 1)) / h");
    m("let L = subst(f, x, 1) + m*(x - 1)");
    m("let T = subst(f, x, 1) + subst(diff(f, x), x, 1)*(x - 1)");
    md(r`‹manipulate(e, h, from, to)› shows ‹e› with a slider for $h$ and a ‹▶ Play› button, like Mathematica's ‹Manipulate›, and ‹column(…)› puts several things under the one slider, like its ‹Column›: here the picture, then the calculation of ‹m›, ‹L› and ‹T› at the same $h$. $h$ runs from $2$ down to $0.05$.`);
    m("manipulate(column(plot([f, L, T], x, -0.5, 3), m, L, T), h, 2, 0.05)");
    md(r`
> [!try]
> Before you press ‹▶ Play›: what number will ‹m› close in on? Then play it. As $h$ shrinks toward $0$ the second point slides down the curve toward $(1, 1)$, and the secant ‹L› turns onto the tangent ‹T›. Under the picture, ‹m› is worked out at each $h$: $\dfrac{(1 + h)^2 - 1}{h}$ with $h$ put in, closing in on $2$, the slope the zoom showed.
`);
    md(r`The slope is never computed *at* $h = 0$, where the fraction is $\frac00$: it is the number the secant slopes settle on. That number gets a name.`);
    md(r`
> [!definition] Derivative
> The derivative of $f$ at $x$ is $f'(x) = \lim_{h \to 0} \dfrac{f(x + h) - f(x)}{h}$: the number the secant slopes settle on, the slope of the line the graph looks like when you zoom in.
`);
    md(r`‹diff(f, x)› is the derivative of $f$ with respect to $x$. The engine takes no limits: it applies rules, one at a time, and each rule is a step you can read, with a dot that says whether the rule is proved in Lean. The rest of this lesson finds where two of those rules come from.`);
    sec("Why the derivative of x² is 2x");
    md(r`Do the limit once, at any $x$. The secant slope of $x^2$ between $x$ and $x + h$, multiplied out:`);
    m("expand(((x + h)^2 - x^2)/h)", { work: true });
    md(r`It is $2x + h$. (Cancelling $h$ assumes $h \neq 0$, and the step says so: at $h = 0$ the fraction means nothing.) As $h$ shrinks, $2x + h$ settles on $2x$. A picture says why. Read $x^2$ as the area of a square of side $x$, and lengthen the side by a little, $dx$:`);
    sc(r`
clock d from 0 to 0.5
noaxes
view -0.3, 2.3, -0.3, 2.3
S = poly(0, 1.5, 1.5 + 1.5*i, 1.5*i) color 2
LX = label(0.75 - 0.15*i, "x") color 2
R = poly(1.5, 1.5 + d, 1.5 + d + 1.5*i, 1.5 + 1.5*i) color 1
T = poly(1.5*i, 1.5 + 1.5*i, 1.5 + (1.5 + d)*i, (1.5 + d)*i) color 1
C = poly(1.5 + 1.5*i, 1.5 + d + 1.5*i, 1.5 + d + (1.5 + d)*i, 1.5 + (1.5 + d)*i) color 3
LR = label(1.5 + d + 0.75*i, "x\,dx") color 1
LT = label(0.75 + (1.5 + d)*i, "x\,dx") color 1
LC = label(1.5 + d + (1.5 + d)*i, "dx^2") color 3
> show S, LX | A square of side $x$: its area is $x^2$.
> show R, T, C, LR, LT, LC; play d to 0.5 in 2s | Lengthen the side by $dx$. The new area is two strips, $x\,dx$ each, and a corner, $dx^2$.
> play d to 0.04 in 4s | Make $dx$ small. The strips thin in proportion to $dx$; the corner, $dx$ times $dx$, vanishes much faster.
`);
    md(r`The area grows by $2x\,dx + dx^2$. Divided by $dx$, that is $2x + dx$: the secant slope above, with $h$ called $dx$. As $dx$ shrinks the corner stops counting, and what is left is the two strips: $d(x^2) = 2x\,dx$. The $2$ in $2x$ is there because the square grows on two sides.`);
    md(r`
> [!try]
> Now a cube of side $x$, volume $x^3$. Lengthen every edge by $dx$, keeping one corner fixed. Some of the new volume is thin slabs of area $x^2$ and thickness $dx$: how many? The rest (rods along the edges, a small cube at the far corner) is a multiple of $dx^2$ or $dx^3$, and vanishes faster. Predict the derivative of $x^3$, then answer the exercise.
`);
    ex("diff(x^3, x)", r`Invent it: from the cube, what is the derivative of $x^3$?`, [
      r`The slabs are on the three faces that do not touch the fixed corner.`,
      r`Three slabs of $x^2\,dx$: divide the new volume by $dx$ and let $dx$ shrink.`,
    ]);
    md(r`Multiplied out, the cube's growth is exactly those pieces: three slabs, three rods and a small cube.`);
    m("expand((x + h)^3 - x^3)");
    md(r`The same count works in any number of dimensions, and so does the algebra: $(x + h)^n = x^n + n x^{n-1} h + (\text{terms with } h^2)$.`);
    sec("Powers, sums and constants");
    md(r`
> [!theorem] Power, sum and constant-multiple rules
> $\dfrac{d}{dx} x^n = n x^{n-1}$ for a whole number $n$ (and, for $x > 0$, for any real $n$); $\quad (f + g)' = f' + g'$: nudge a sum and each part adds its own change; $\quad (c f)' = c f'$: stretch a graph upward and every slope stretches with it; and a constant has derivative $0$.
`);
    m("diff(x^5, x)", { work: true });
    md(r`A polynomial takes all four. Step through it: before each ‹▸ Next step›, say which rule comes next.`);
    m("diff(3x^4 - 2x + 7, x)", { step: 0 });
    ex("diff(x^4 - 5x^2 + 2, x)", r`Differentiate $x^4 - 5x^2 + 2$.`, [
      r`Differentiate term by term: the sum rule.`,
      r`Each term: $\frac{d}{dx}\, a x^n = a n x^{n-1}$, and the constant $2$ has derivative $0$.`,
    ]);
    sec("Products");
    md(r`Now a product $f g$. The natural guess is the product of the derivatives, $f' g'$. Test it where the answer is known: $x^2 \cdot x^3 = x^5$, whose derivative is $5x^4$. The guess gives:`);
    m("diff(x^2, x) * diff(x^3, x)");
    md(r`
> [!mistake]
> $6x^3$ is not $5x^4$; it is not even the right power. The derivative of a product is **not** the product of the derivatives.
`);
    md(r`Go back to areas. Read $f g$ as a rectangle with sides $f$ and $g$, and nudge $x$: $f$ grows by $df$, $g$ by $dg$.`);
    sc(r`
clock d from 0 to 0.5
noaxes
view -0.4, 3, -0.4, 2.1
B = poly(0, 2, 2 + 1.2*i, 1.2*i) color 2
LF = label(1 - 0.2*i, "f") color 2
LG = label(-0.2 + 0.6*i, "g") color 2
R = poly(2, 2 + d, 2 + d + 1.2*i, 2 + 1.2*i) color 1
LR = label(2 + d + 0.6*i, "g\,df") color 1
T = poly(1.2*i, 2 + 1.2*i, 2 + (1.2 + 0.6*d)*i, (1.2 + 0.6*d)*i) color 4
LT = label(1 + (1.2 + 0.6*d)*i, "f\,dg") color 4
C = poly(2 + 1.2*i, 2 + d + 1.2*i, 2 + d + (1.2 + 0.6*d)*i, 2 + (1.2 + 0.6*d)*i) color 3
LC = label(2 + d + (1.2 + 0.6*d)*i, "df\,dg") color 3
> show B, LF, LG | A rectangle with sides $f$ and $g$: its area is the product $fg$.
> show R, LR, T, LT, C, LC; play d to 0.5 in 2s | Nudge $x$: $f$ grows by $df$ and $g$ by $dg$. The new area is a strip $g\,df$, a strip $f\,dg$ and a corner $df\,dg$.
> play d to 0.05 in 4s | Make the nudge small. The strips shrink in proportion to it; the corner, a product of two small changes, vanishes faster.
`);
    md(r`
> [!theorem] Product rule
> $d(fg) = g\,df + f\,dg + df\,dg$, and the corner vanishes faster than the nudge: $(fg)' = f'g + fg'$. The guess $f'g'$ is what survives in the corner alone, $df\,dg = f'g'\,dx^2$: the one piece that does not count.
`);
    md(r`On $x^2 \cdot x^3$: $2x \cdot x^3 + x^2 \cdot 3x^2 = 5x^4$, as it should be. Step through a product whose factors do not merge:`);
    m("diff(x^2 * sin(x), x)", { step: 0 });
    ex("diff(x^3 * cos(x), x)", r`Differentiate $x^3 \cos x$.`, [
      r`It is a product: $f = x^3$ and $g = \cos x$.`,
      r`$f' = 3x^2$ and $g' = -\sin x$; now $f'g + fg'$.`,
    ]);
    ex("diff(exp(x) * cos(x), x)", r`Differentiate $e^x \cos x$. (Type $e^x$ as ‹exp(x)›.)`, [
      r`$(e^x)' = e^x$: the exponential is its own derivative.`,
      r`Any correct form is accepted: $e^x \cos x - e^x \sin x$ and $e^x(\cos x - \sin x)$ reduce to the same normal form.`,
    ]);
    md(r`
> [!summary]
> Zoom in on a smooth curve and it looks like a line: the derivative is that line's slope, the number the secant slopes settle on. The power rule is the strips of a growing square (the slabs of a growing cube), the product rule the strips of a growing rectangle; in both the corner vanishes. These rules reach $x^2$ and $\sin x$, but not $\sin(x^2)$, a function inside another: that is the next lesson.
`);
  });

  add("02-chain-rule.chalk", "The chain rule", "Functions of functions: follow a nudge through the inner function and then the outer one, and see why the inner derivative comes out in front.", ({ sec, md, m, ex, sc }) => {
    sec("The chain rule");
    md(r`
> [!goal]
> Differentiate a function of a function, such as $\sin(x^2)$, and see why the derivative of the inside comes out in front.
`);
    md(r`The rules so far handle $x^2$ and $\sin x$, but not $\sin(x^2)$: the sine of something that is itself changing. The natural guess is to differentiate the outside and leave the inside alone, giving $\cos(x^2)$. Plot the true derivative against the guess:`);
    m("plot([diff(sin(x^2), x), cos(x^2)], x, 0, 3)");
    md(r`
> [!mistake]
> The guess $\cos(x^2)$ is wrong: the true derivative is $2x\cos(x^2)$, the guess times $2x$, so they agree only at $x = \frac12$ and where both are $0$. $2x$ is the derivative of the inside. Why should it multiply?
`);
    sec("Follow a nudge");
    md(r`Follow a small nudge through each function in turn, on three number lines: $x$ on top, $x^2$ in the middle, $\sin x^2$ at the bottom.`);
    sc(r`
clock a from 1 to 1.5
noaxes
view -1.4, 3.3, -0.5, 2.5
X = segment(-1.2 + 2*i, 3.2 + 2*i) faint color 6
G = segment(-1.2 + i, 3.2 + i) faint color 6
F = segment(-1.2, 3.2) faint color 6
LX = label(-1.3 + 2*i, "x") color 6
LG = label(-1.3 + i, "x^2") color 6
LF = label(-1.3 + 0*i, "\sin x^2") color 6
DX = arrow(a + 2*i, a + 0.2 + 2*i) thick color 1
DG = arrow(a^2 + i, (a + 0.2)^2 + i) thick color 2
DF = arrow(sin(a^2), sin((a + 0.2)^2)) thick color 3
M1 = segment(a + 2*i, a^2 + i) dashed color 6
M2 = segment(a^2 + i, sin(a^2)) dashed color 6
> show DX | A nudge to $x$.
> show M1, DG | Squaring turns it into a nudge to $x^2$, about $2x$ times as long: the inner derivative.
> show M2, DF | The sine scales that nudge by $\cos(x^2)$: the outer derivative, taken where the inside is.
> play a to 1.5 in 6s | Move $x$ from $1$ to $1.5$. The middle nudge grows, about $2x$ times the top one; the bottom one is the middle one times $\cos(x^2)$, which falls to $0$ at $x^2 = \pi/2$ and then turns the nudge round.
`);
    md(r`A nudge $dx$ moves $x^2$ by about $2x\,dx$. That nudge, $dg = 2x\,dx$, moves $\sin g$ by about $\cos(g)\,dg$, with $g = x^2$. Altogether $d(\sin x^2) \approx \cos(x^2) \cdot 2x \cdot dx$. The guess forgot that the inside moves at its own rate, $2x$ times as fast as $x$.`);
    md(r`
> [!theorem] Chain rule
> $\dfrac{d}{dx} f(g(x)) = f'(g(x))\, g'(x)$, where $g$ is differentiable at $x$ and $f$ at $g(x)$: the outer derivative, taken at the inner function, times the inner derivative. In nudges: $dg = g'(x)\,dx$ and $df = f'(g)\,dg$.
`);
    m("diff(sin(x^2), x)", { step: 0 });
    md(r`
> [!try]
> Predict the derivative of $e^{3x}$ before you open the work: what is the inside, and how fast does it move?
`);
    m("diff(exp(3x), x)", { work: true });
    sec("The inner derivative comes out in front");
    md(r`
> [!try]
> Drag ‹a›. In $\sin(ax)$ the inside runs $a$ times as fast as $x$, so the wave goes by $a$ times as fast: the derivative $a\cos(ax)$ has the inner derivative $a$ in front, its curve is $a$ times taller, and the slopes are $a$ times steeper.
`);
    m("let a = 2", { slider: [1, 6, 1] });
    m("diff(sin(a*x), x)");
    m("plot([sin(a*x), diff(sin(a*x), x)], x, 0, 6.28)");
    sec("Chains inside chains");
    md(r`A power of a sum is a chain too: the outer function is $u^5$, the inner $2x + 1$.`);
    m("diff((2x + 1)^5, x)", { step: 0 });
    md(r`Three layers make three factors, one per layer, each taken at what is inside it:`);
    m("diff(exp(sin(x^2)), x)", { work: true });
    ex("diff(cos(x^3), x)", r`Differentiate $\cos(x^3)$.`, [
      r`The outer function is $\cos u$, the inner $u = x^3$.`,
      r`$(\cos u)' = -\sin u$ and $(x^3)' = 3x^2$.`,
    ]);
    ex("diff(exp(x^2), x)", r`Differentiate $e^{x^2}$. (Type it as ‹exp(x^2)›.)`, [
      r`The outer function is $e^u$, whose derivative is itself.`,
    ]);
    ex("diff((x^2 + 1)^3, x)", r`Differentiate $(x^2 + 1)^3$.`, [
      r`The outer function is $u^3$, the inner $u = x^2 + 1$.`,
      r`Factored or multiplied out, either form is right: the check compares normal forms.`,
    ]);
    ex("diff(ln(x), x)", r`Invent it: for $x > 0$, $e^{\ln x} = x$. Differentiate both sides, using the chain rule on the left (the inside is $\ln x$), and solve for the derivative of $\ln x$.`, [
      r`The left side's derivative is $e^{\ln x} \cdot (\ln x)'$, which is $x \cdot (\ln x)'$.`,
      r`The right side's derivative is $1$.`,
    ]);
    md(r`
> [!note] Where this goes
> A neural network is a chain of simple functions, and training one needs the derivative of its error with respect to every weight: the chain rule, many times over. [Backpropagation](#course=calculus&lesson=2&app=1), an optional notebook beside this lesson, works it through for one neuron and shows why doing it from the output backwards is what makes it cheap.
`);
    md(r`
> [!summary]
> Follow a nudge: the inside stretches it by $g'(x)$, then the outside by $f'(g)$. The derivative of the inside comes out in front because the inside moves at its own rate. One chain is worth a lesson of its own: $e^{it}$, where the inside is multiplied by $i$. What does a point do whose velocity is its position times $i$?
`);
  });
  app("02a-backpropagation.chalk", "Backpropagation", "A neuron's error as a chain of functions: the forward pass as numbers, the backward pass as the chain rule link by link, backprop's computation graph checked against diff, why backwards is cheap, and one step of gradient descent.", ({ sec, md, m, ex }) => {
    sec("Backpropagation");
    md(r`
> [!goal]
> Find how a neuron's error changes with each of its weights, by the chain rule applied link by link, and see why doing it from the output backwards gives every weight's derivative for the price of one pass.
`);
    md(r`An application of lesson 2, outside the course's order: nothing later depends on it. It uses partial derivatives, which are ordinary derivatives with the other variables held fixed: ‹diff(x*y, x)› is ‹y›.`);
    sec("One neuron");
    md(r`
> [!definition] A neuron
> A **neuron** takes an input $x$, multiplies it by a **weight** $w$, adds a **bias** $b$, and passes the result through an **activation**, here the **sigmoid** $\sigma(z) = \dfrac{1}{1 + e^{-z}}$, a smooth step from $0$ to $1$. Its output is $a = \sigma(wx + b)$.
`);
    m("plot(1/(1 + exp(-u)), u, -6, 6)");
    md(r`**Training** chooses $w$ and $b$ so that, for an input $x$, the output is close to the answer we want, the **target** $y$. How far off it is, is measured by the **loss** $L = (a - y)^2$: zero when the output is right, larger the further off it is. One training example: the input $2$, the target $1$.`);
    m("let x = 2");
    m("let y = 1");
    m("let L = (1/(1 + exp(-(w*x + b))) - y)^2");
    md(r`The **forward pass** computes the loss the way the neuron does, a piece at a time. Start from $w = 0.5$ and $b = 0$:`);
    m("let z1 = 0.5*x + 0");
    m("let a1 = N(1/(1 + exp(-z1)))");
    m("N((a1 - y)^2)");
    md(r`The output is $0.731$ where it should be $1$, and the loss is $0.0723$. To lower it, nudge $w$ and $b$ the way that makes $L$ smaller: that needs the slope of $L$ in each direction, the **partial derivatives** $\partial L / \partial w$ and $\partial L / \partial b$. Together they are the **gradient**.`);
    sec("The chain rule, link by link");
    md(r`The loss is a chain: $w$ makes $z = wx + b$, $z$ makes $a = \sigma(z)$, and $a$ makes $L = (a - y)^2$. By the chain rule, a nudge to $w$ is stretched by each link in turn:
$$\frac{\partial L}{\partial w} = \frac{\partial L}{\partial a} \cdot \frac{\partial a}{\partial z} \cdot \frac{\partial z}{\partial w}.$$
Each link on its own is easy. The loss, as a function of the output $u$, is $2(u - y)$ (here with $y = 1$ put in):`);
    m("diff((u - y)^2, u)");
    md(r`The sigmoid, which comes out as $\sigma(u)\,(1 - \sigma(u))$ once you look twice (try it: $\sigma = \frac{1}{1 + e^{-u}}$ and $1 - \sigma = \frac{e^{-u}}{1 + e^{-u}}$):`);
    m("diff(1/(1 + exp(-u)), u)");
    md(r`And $z = wx + b$, whose derivative is $x$ with respect to $w$ (here $2$, since ‹x› is bound to $2$) and $1$ with respect to $b$:`);
    m("diff(w*x + b, w)");
    md(r`
Now at the point. With $a = 0.7311$:

- $\partial L / \partial a = 2(a - y) = 2(0.7311 - 1) = -0.5379$;
- $\partial a / \partial z = a(1 - a) = 0.7311 \cdot 0.2689 = 0.1966$;
- so $\partial L / \partial z = -0.5379 \cdot 0.1966 = -0.1058$;
- and $\partial L / \partial w = -0.1058 \cdot x = -0.2115$, while $\partial L / \partial b = -0.1058 \cdot 1 = -0.1058$.
`);
    m("N(2*(a1 - y) * a1*(1 - a1) * x)");
    md(r`The same number as differentiating the whole loss at once and putting the point in:`);
    m("N(subst(subst(diff(L, w), w, 0.5), b, 0))");
    md(r`
> [!try]
> Before reading on: which factor did $\partial L / \partial w$ and $\partial L / \partial b$ have in common? How much of the work for one could the other reuse?
`);
    sec("The computation graph");
    md(r`
> [!definition] Backpropagation
> Draw the loss as a **computation graph**: a node for each input and each operation, with an arrow from each node to the ones that read it. **Backpropagation** makes two passes over it. The **forward pass** gives every node its value, from the inputs up. The **backward pass** gives every node its **gradient**, how much the loss changes per unit change of that node: the loss's own is $1$, and a node's is the gradient of the node that reads it times the local derivative on the arrow (summed, if several nodes read it).
`);
    md(r`‹backprop(f, [w, b], [0.5, 0])› does both passes at the point $w = 0.5$, $b = 0$, and draws the graph: each box shows its value (=) and its gradient (∂), each arrow its local derivative. Open the work to see each node computed, forwards and then backwards. The last step checks the answer against ‹diff›.`);
    m("backprop(L, [w, b], [0.5, 0])", { work: true });
    md(r`The node $w \cdot 2 + b$ is $z$. Its gradient, $-0.1058$, is computed once, in the backward pass, and then used twice: times $2$ for $w$, and times $1$ for $b$. That shared factor is the answer to the question above.`);
    sec("Why backwards");
    md(r`
Lesson 2 followed a nudge *forwards*, from $x$ to the output. Done that way, every weight needs its own pass: nudge $w$ and follow it to the loss, then nudge $b$ and follow that. With $n$ weights, that is $n$ passes through the network.

Going *backwards*, one pass from the loss gives the gradient of every node at once, because a node's gradient depends only on the nodes above it, each computed once and then shared by everything below. Every weight's derivative costs about as much as one more evaluation of the network. A network with a million weights needs one backward pass, not a million forward ones; that is why neural networks can be trained at all.
`);
    md(r`Two neurons in a row: a hidden neuron $h = \sigma(w x)$ feeds an output $v h$. Both gradients come out of the one backward pass, and both pass through the node $v h - y$:`);
    m("backprop((v/(1 + exp(-(w*x))) - y)^2, [w, v], [1, 0.5])", { work: true });
    md(r`
> [!mistake]
> Backpropagation is not an approximation of the derivative. It is the chain rule, exactly, done in a good order. The only rounding is the computer's arithmetic, which the check against ‹diff› bounds.
`);
    sec("One step downhill");
    md(r`
> [!definition] Gradient descent
> The gradient points the way the loss increases fastest, so step the other way: $(w, b) \leftarrow (w, b) - r \cdot \nabla L$, for a small **learning rate** $r$.
`);
    md(r`Bind the gradient, step with $r = 2$, and evaluate the loss at the new weights:`);
    m("let g = backprop(L, [w, b], [0.5, 0])");
    m("let p = [0.5, 0] - 2*g");
    m("N(subst(subst(L, w, p[[1]]), b, p[[2]]))");
    md(r`The loss fell from $0.0723$ to $0.0128$. Training repeats this step over many examples, many times; each step needs the gradient, and backpropagation is how it is found.`);
    sec("Exercises");
    md(r`A neuron without the sigmoid, $z = 3w + b$, for the input $3$ and the target $5$, has loss $(3w + b - 5)^2$. Answer a gradient as a row, ‹[∂L/∂w, ∂L/∂b]›.`);
    ex("diff((3w + b - 5)^2, w)", r`Differentiate the loss $(3w + b - 5)^2$ with respect to $w$, holding $b$ fixed.`, [
      r`The outer function is $u^2$, the inner $u = 3w + b - 5$, whose derivative with respect to $w$ is $3$.`,
    ]);
    ex("backprop((3w + b - 5)^2, [w, b], [1, 0])", r`Find the gradient of $(3w + b - 5)^2$ at $w = 1$, $b = 0$, as ‹[∂L/∂w, ∂L/∂b]›.`, [
      r`Forward: $z = 3$, so $z - 5 = -2$. Backward: the loss's derivative with respect to $z$ is $2(z - 5) = -4$.`,
      r`Then multiply by each local derivative: $3$ for $w$, $1$ for $b$.`,
    ], { hide: true });
    ex("[1, 0] - 0.1*[-12, -4]", r`The gradient at $w = 1$, $b = 0$ is $[-12, -4]$. Take one step of gradient descent with learning rate $0.1$: what are the new $[w, b]$?`, [
      r`Subtract $0.1$ times the gradient: $1 - 0.1 \cdot (-12)$ for $w$.`,
    ], { hide: true });
    ex("diff(1/(1 + exp(-u)), u)", r`Differentiate the sigmoid $\dfrac{1}{1 + e^{-u}}$. Write it with ‹exp›.`, [
      r`It is $(1 + e^{-u})^{-1}$: the outer function is $t^{-1}$, the inner $1 + e^{-u}$.`,
      r`The inner derivative is $-e^{-u}$, and $(t^{-1})' = -t^{-2}$.`,
    ]);
    md(r`
> [!summary]
> A network's loss is a chain of simple functions, so its derivative with respect to a weight is a product of local derivatives, one per link. Backpropagation computes every node's value going forwards and every node's gradient going backwards, sharing each product with everything below it, so all the weights' derivatives cost about one pass. Gradient descent then steps the weights against the gradient.
`);
  });
  add("03-circles.chalk", "Circles, exponentials and rotation", "Why e^(it) walks round the unit circle: cosine and sine as shadows, multiplying by i as a quarter turn, Euler's formula, angles that add, and arctan as an angle.", ({ sec, md, m, ex, sc }) => {
    sec("Circles, exponentials and rotation");
    md(r`
> [!goal]
> See why $e^{it}$ walks round the unit circle, and read the derivatives of $\cos$ and $\sin$, Euler's formula and the angle-sum formulas off that one picture.
`);
    md(r`This lesson works in the complex plane: the number $a + bi$ is the point $(a, b)$, and ‹i› is typed as it is. A cell that mentions ‹i› is read over $\mathbb{C}$, and its steps are judged by the rules' proofs there.`);
    sec("A point going round the circle");
    md(r`
> [!definition] Cosine and sine
> Walk a distance $t$ round the unit circle, counterclockwise from $1$. Where you stand is $\cos t + i \sin t$: the **cosine** is your shadow on the horizontal axis, the **sine** your shadow on the vertical one.
`);
    sc(r`
clock t from 0 to 2pi
C = curve(exp(i*s), s, 0, 2pi) faint color 6
P = point(exp(i*t)) thick color 1
W = trace(P) color 1
R = arrow(0, P) color 1
L = label(P, "\cos t + i \sin t") color 1
X = point(cos(t)) color 2
DX = segment(P, X) dashed color 2
Y = point(i*sin(t)) color 3
DY = segment(P, Y) dashed color 3
> show C | The unit circle: every point at distance $1$ from $0$.
> show P, R, L, W; play t to 0.7 in 2s | Walk a distance $t$ round it, counterclockwise from $1$. Where you stand is $\cos t + i \sin t$.
> show X, DX, Y, DY | The **cosine** is your shadow on the horizontal axis (blue), the **sine** your shadow on the vertical one (green).
> play t to pi/2 in 2s | A quarter of the way round, at $t = \pi/2$, the sine is at its peak and the cosine is $0$.
> play t to 2pi in 5s | Once round: each shadow swings between $-1$ and $1$, the sine a quarter turn behind the cosine.
`);
    md(r`Unrolled against the distance walked, the two shadows are the familiar waves:`);
    sc(r`
clock t from 0.01 to 2pi
view 0, 6.3, -1.25, 1.25
Cw = graph(cos(x), x, 0, t) color 2
Sw = graph(sin(x), x, 0, t) color 3
Q = point(t + i*cos(t)) color 2
P = point(t + i*sin(t)) color 3
> show Cw, Q, Sw, P; play t to 2pi in 6s | The cosine starts at $1$, the sine at $0$; each is the other shifted by a quarter turn, $\pi/2$.
`);
    md(r`
> [!try]
> The same walk as a calculation you can stop anywhere: drag ‹T›, and the arc, the radius and the drop to the axis are worked out at that $T$.
`);
    m("manipulate(plot([cos(2*pi*t/T) + i*sin(2*pi*t/T), cos(t) + i*sin(t), (t/T)*(cos(T) + i*sin(T)), cos(T) + i*(t/T)*sin(T)], t, 0, T), T, 0.05, 6.28)");
    sec("Multiplying by i is a quarter turn");
    md(r`$i \cdot (a + bi) = -b + ai$: the point $(a, b)$ goes to $(-b, a)$, the same distance from $0$ and a quarter turn further round.`);
    m("i*(3 + 4i)", { work: true });
    m("plot([t*(3 + 4i), t*i*(3 + 4i)], t, 0, 1)");
    m("abs(3 + 4i) - abs(i*(3 + 4i))");
    sec("A rate that turns");
    md(r`$e^x$ is the function whose rate of change is itself. Ask the same of a point moving in the plane, but with a quarter turn: a point $z(t)$ whose velocity is always $i\,z(t)$. The velocity is the position turned a quarter, so it is always at right angles to the radius: the point never moves toward $0$ or away from it, only round it. Starting from $1$, at speed $1$, it walks the unit circle. That point is $e^{it}$:`);
    sc(r`
clock t from 0 to 2pi
C = curve(exp(i*s), s, 0, 2pi) faint color 6
P = point(exp(i*t)) thick color 1
R = arrow(0, P) color 1
LP = label(P, "e^{it}") color 1
V = arrow(P, (1 + i)*exp(i*t)) color 4
LV = label((1 + i)*exp(i*t), "i\,e^{it}") color 4
E = eq(diff(exp(i*t), t))
> show C, P, R, LP | The point $e^{it}$, and its radius.
> show E; work E | Its velocity, by the chain rule: $i\,e^{it}$.
> show V, LV | Multiplying by $i$ turns a quarter, so the velocity is the radius turned a quarter: always at right angles to it.
> play t to 2pi in 6s | Never along the radius, always across it: the point neither nears $0$ nor leaves it. It goes round.
`);
    m("diff(exp(i*t), t)", { work: true });
    md(r`
> [!theorem] Euler's formula
> $e^{it} = \cos t + i \sin t$: the exponential with a turning rate is the walk round the circle. ‹exptotrig› applies it.
`);
    m("exptotrig(exp(i*pi/3))", { work: true });
    m("exp(i*pi) + 1", { work: true });
    md(r`Write both sides of $\frac{d}{dt} e^{it} = i\,e^{it}$ with Euler's formula. The left is $\cos' t + i \sin' t$; the right is the position turned a quarter. Their real and imaginary parts are the derivatives of cosine and sine, read off the picture:`);
    m("expand(exptotrig(diff(exp(i*t), t)))");
    sec("Compound growth, turned");
    md(r`$e = \lim_{n \to \infty} (1 + 1/n)^n$: grow by a fraction $1/n$, $n$ times over.`);
    m("let n = 4", { slider: [1, 64, 1] });
    m("N((1 + 1/n)^n)");
    md(r`
> [!try]
> Now grow by $i\pi/n$ instead, $n$ times: each step multiplies by $1 + i\pi/n$, a small turn and a slight stretch. The path below runs from $1$ through the powers $(1 + i\pi/n)^k$. Drag ‹n› up: the stretch fades, the path settles onto the circle, and it ends at $e^{i\pi} = -1$.
`);
    sc(r`
clock n from 1 to 40
C = curve(exp(i*s), s, 0, pi) faint color 6
M = point(-1) color 4
LM = label(M, "-1") color 4
S = curve((1 + i*pi/n)^(n*s/pi), s, 0, pi) color 1
E = point((1 + i*pi/n)^n) thick color 1
> show C, M, LM | Half way round the circle: the walk $e^{i\pi}$ takes, from $1$ to $-1$.
> show S, E | One step of $1 + i\pi$ overshoots: a turn, but a stretch too.
> play n to 40 in 7s | Split it into $n$ steps of $1 + i\pi/n$. As $n$ grows the stretch fades, the path settles onto the circle, and it ends at $e^{i\pi} = -1$.
`);
    md(r`The same path with a slider of your own, through the powers $(1 + i\pi/n)^k$:`);
    m("plot([cos(t) + i*sin(t), (1 + i*pi/n)^(n*t/pi)], t, 0, pi)");
    m("N((1 + i*pi/n)^n)");
    sec("Angles add when you multiply");
    sc(r`
clock b from 0.01 to 2
C = curve(exp(i*s), s, 0, 2pi) faint color 6
AA = curve(0.3*exp(i*s), s, 0, 0.6) color 2
A = arrow(0, exp(0.6*i)) color 2
LA = label(exp(0.6*i), "e^{ia}") color 2
BB = curve(0.45*exp(i*s), s, 0, b) color 3
B = arrow(0, exp(i*b)) color 3
LB = label(exp(i*b), "e^{ib}") color 3
PP = curve(0.6*exp(i*s), s, 0, 0.6 + b) color 1
P = arrow(0, exp(i*(0.6 + b))) thick color 1
LP = label(exp(i*(0.6 + b)), "e^{ia} e^{ib}") color 1
> show C, AA, A, LA | A turn by $a$: the point $e^{ia}$.
> show BB, B, LB | A turn by $b$.
> show PP, P, LP | Their product is the turn by $a$ followed by the turn by $b$: angle $a + b$.
> play b to 2 in 5s | As $b$ grows the product turns with it, always $a$ ahead. Multiplying points on the circle adds their angles.
`);
    md(r`$e^{ia}\,e^{ib} = e^{i(a + b)}$: turning by $a$ and then by $b$ is turning by $a + b$. Expand both sides with Euler's formula and compare real parts and imaginary parts.`);
    m("expand(exptotrig(exp(i*a))*exptotrig(exp(i*b)))");
    m("expand(exptotrig(exp(i*(a + b))))");
    md(r`
> [!theorem] Angle sums
> $\cos(a + b) = \cos a \cos b - \sin a \sin b$ and $\sin(a + b) = \sin a \cos b + \cos a \sin b$: the real and imaginary parts of one product of turns.
`);
    sec("The angle of a point");
    md(r`‹abs(z)› is the distance from $0$ and ‹arg(z)› the angle from the positive real axis, so $z = |z|\,e^{i \arg z}$. For a point $1 + iy$, to the right of $0$, the angle is $\arctan y$.`);
    m("let z = 1 + i");
    m("abs(z)");
    m("N(arg(z))");
    m("N(arctan(1))");
    md(r`So ‹arctan› measures an angle, and its derivative $\dfrac{1}{1 + y^2}$ is how fast the angle grows as the point climbs the vertical line through $1$. Adding those small turns from $y = 0$ to $y = 1$ gives the angle to $1 + i$, an eighth of a turn, $\pi/4$; four of them make $\pi$.`);
    sc(r`
clock y from 0.01 to 1
view -0.3, 1.5, -0.25, 1.15
C = curve(exp(i*s), s, 0, pi/2) faint color 6
K = segment(1, 1 + i) faint color 6
AR = curve(0.35*exp(i*s), s, 0, arctan(y)) thick color 2
LA = label(0.36*exp(i*arctan(y)/2), "\arctan y") color 2
R = arrow(0, P) color 1
P = point(1 + i*y) thick color 1
LP = label(P, "1 + iy") color 1
> show C, K, R, P, LP | A point climbing the vertical line through $1$: the point $1 + iy$.
> show AR, LA | Its angle from the real axis is $\arctan y$.
> play y to 1 in 6s | The angle grows fast at first and slower as the point climbs, at the rate $\frac{1}{1 + y^2}$. At $y = 1$ it is an eighth of a turn, $\pi/4$.
`);
    m("integrate(1/(1 + y^2), y)", { work: true });
    m("N(4*integrate(1/(1 + y^2), y, 0, 1))");
    sec("Circles riding on circles");
    md(r`A sum of terms $c_k e^{ikt}$ is circles riding on circles, each turning $k$ times per lap, with radius $|c_k|$. ‹epicycles› draws them; enough of them trace any closed curve you can draw, as closely as you like, which is what the *Llamas* notebook does.`);
    m("epicycles(exp(i*t) + exp(3*i*t)/3, t)");
    ex("i*(1 + 2i)", r`Turn $1 + 2i$ a quarter turn counterclockwise about $0$.`, [
      r`Multiply by $i$, and use $i^2 = -1$.`,
    ], { hide: true });
    ex("exptotrig(exp(i*pi/2))", r`Where is $e^{i\pi/2}$? Give it as a complex number.`, [
      r`A walk of $\pi/2$ round the unit circle is a quarter turn from $1$.`,
    ], { hide: true });
    ex("diff(exp(3*i*t), t)", r`Differentiate $e^{3it}$ with respect to $t$.`, [
      r`The chain rule: the inner derivative is $3i$.`,
    ]);
    ex("expand((cos(t) + i*sin(t))^2)", r`Square $\cos t + i \sin t$ and multiply it out, in terms of $\cos t$ and $\sin t$. (Its real part is $\cos 2t$: why?)`, [
      r`$(a + bi)^2 = a^2 - b^2 + 2abi$.`,
      r`Squaring $e^{it}$ doubles the angle, so the square is $e^{2it} = \cos 2t + i \sin 2t$.`,
    ]);
    md(r`
> [!summary]
> Multiplying by $i$ turns a quarter, so a rate of $i$ times the position goes round a circle: $e^{it} = \cos t + i\sin t$. The derivatives of $\cos$ and $\sin$, the angle-sum formulas and $\arctan$ as an angle all come from that walk. Now flip one sign: $x^2 - y^2 = 1$ is a hyperbola. What walks it the way $(\cos t, \sin t)$ walks the circle, and what does $t$ measure there, where it cannot be an angle?
`);
  });

  // the sectors of the circle and the hyperbola, as polygons through points of the arc
  const arc = (pt, n = 12) => Array.from({ length: n + 1 }, (_, k) => pt(`${k}*t/${n}`)).join(", ");
  add("04-hyperbolic.chalk", "Hyperbolic functions: the other circle", "cosh and sinh found by factoring the hyperbola as the circle factors over ℂ: the even and odd parts of e^x, the area that t measures on both curves, and derivatives with no minus sign.", ({ sec, md, m, ex, sc }) => {
    sec("Hyperbolic functions: the other circle");
    md(r`
> [!goal]
> Find the functions that walk the hyperbola $x^2 - y^2 = 1$ as $\cos$ and $\sin$ walk the circle, and read their derivatives off that picture.
`);
    md(r`The circle $x^2 + y^2 = 1$ is walked by $(\cos t, \sin t)$. Flip one sign and $x^2 - y^2 = 1$ is a hyperbola. What walks that?`);
    sec("Factor the hyperbola");
    md(r`Look again at how the circle was walked. Over $\mathbb{C}$ its equation factors, $x^2 + y^2 = (x + iy)(x - iy)$, and the point $x + iy = e^{it}$ makes the other factor $x - iy = e^{-it}$, so the product is $1$. The hyperbola's equation factors with no $i$ at all: $x^2 - y^2 = (x + y)(x - y)$.`);
    md(r`
> [!try]
> Invent it: copy the circle's move without the $i$, and set $x + y = e^t$. What must $x - y$ be for the product to be $1$? Solve the two equations for $x$ and $y$ before reading on.
`);
    md(r`$x - y = e^{-t}$; adding and subtracting the two equations gives $x = \frac{e^t + e^{-t}}{2}$ and $y = \frac{e^t - e^{-t}}{2}$. Any positive number in place of $e^t$ would give a point of the right branch. $e^t$ is the circle's choice with the $i$ taken out, and the rest of the lesson shows what it buys: $t$ measures the same thing on both curves, and the derivatives come out as simply as $\cos' = -\sin$.`);
    md(r`
> [!definition] Hyperbolic cosine and sine
> $\cosh x = \dfrac{e^x + e^{-x}}{2}$, the average of $e^x$ and its mirror image $e^{-x}$; and $\sinh x = \dfrac{e^x - e^{-x}}{2}$, half their difference.
`);
    md(r`The engine reads ‹cosh›, ‹sinh› and ‹tanh› as these definitions in ‹exp›, so its answers come back in exponentials: everything about them is something about $e^x$.`);
    sec("Even and odd parts of e^x");
    sc(r`
clock t from -1.39 to 1.4
view -2, 2, -2.2, 4.6
Ep = graph(exp(x), x, -1.5, 1.5) faint color 1
Em = graph(exp(-x), x, -1.5, 1.5) faint color 2
A = point(t + i*exp(t)) color 1
B = point(t + i*exp(-t)) color 2
AB = segment(A, B) dashed color 6
Mc = point(t + i*cosh(t)) thick color 3
Cg = graph(cosh(x), x, -1.4, t) thick color 3
Cf = graph(cosh(x), x, -1.4, 1.4) thick color 3
D = segment(Mc, A) thick color 4
Ms = point(t + i*sinh(t)) thick color 4
Sf = graph(sinh(x), x, -1.4, 1.4) thick color 4
> show Ep, Em | $e^x$ (orange) grows to the right; its mirror image $e^{-x}$ (blue) grows to the left.
> show A, B, AB, Mc, Cg; play t to 1.4 in 5s | At every $x$, take the point halfway between them: their average, $\cosh x$ (green). It is symmetric, an **even** function, lowest at $\cosh 0 = 1$.
> hide Cg; show Cf, D | From the average up to $e^x$ is half their difference: $\sinh x$ (pink). So $e^x = \cosh x + \sinh x$.
> show Ms, Sf | Drawn on its own, $\sinh x$ is **odd**: through $0$, and turned half a turn about it.
> play t to -1.39 in 5s | Walk back. At every $x$, $e^x = \cosh x + \sinh x$ and $e^{-x} = \cosh x - \sinh x$: an even part and an odd part, the way every function splits.
`);
    m("cosh(x)");
    m("expand(cosh(x) + sinh(x))", { work: true });
    m("expand(cosh(x) - sinh(x))");
    m("cosh(-x) - cosh(x)");
    sec("The hyperbola");
    md(r`$(\cos t, \sin t)$ stays on the circle because $\cos^2 t + \sin^2 t = 1$. The hyperbolic pair was built to satisfy the same equation with one sign changed; multiplied out, the definitions confirm it:`);
    m("expand(cosh(x)^2 - sinh(x)^2)");
    md(r`
> [!theorem] The unit hyperbola
> $\cosh^2 t - \sinh^2 t = 1$: the point $(\cosh t, \sinh t)$ lies on the hyperbola $x^2 - y^2 = 1$, on its right branch, since $\cosh t > 0$.
`);
    sc(r`
clock t from 0 to 1.4
view -1.7, 2.7, -1.5, 2.45
C = curve(exp(i*s), s, 0, 2pi) faint color 6
H = curve(cosh(s) + i*sinh(s), s, -1.5, 1.5) color 3
Q = point(exp(i*t)) thick color 1
RQ = segment(0, Q) color 1
P = point(cosh(t) + i*sinh(t)) thick color 3
R = segment(0, P) color 3
X = point(cosh(t)) color 2
DX = segment(P, X) dashed color 2
Y = point(i*sinh(t)) color 4
DY = segment(P, Y) dashed color 4
V = value(cosh(t)^2 - sinh(t)^2, "\cosh^2 t - \sinh^2 t = ")
SC = poly(0, ${arc((u) => `exp(i*${u})`)}) color 1
SH = poly(0, ${arc((u) => `cosh(${u}) + i*sinh(${u})`)}) color 3
Ar = value(t/2, "\text{each shaded area} = ")
> show C, Q, RQ | The unit circle, $x^2 + y^2 = 1$, and $(\cos t, \sin t)$ on it.
> show H, P, R | The unit hyperbola, $x^2 - y^2 = 1$, and $(\cosh t, \sinh t)$ on it: the same recipe with one sign flipped.
> show X, DX, Y, DY, V; play t to 1.4 in 4s | The shadows of the green point are $\cosh t$ (blue) and $\sinh t$ (pink). The point runs out along the hyperbola, and $\cosh^2 t - \sinh^2 t$ never leaves $1$.
> hide X, DX, Y, DY, V; play t to 0 in 2s | So what is $t$? On the circle it is an angle. On the hyperbola it is not: the green segment's angle never reaches $45°$, however large $t$ grows.
> show SC, SH, Ar; play t to 1.4 in 5s | But on both, $t$ measures an **area**: the sector swept out from $1$ has area $\frac{t}{2}$, on the circle and on the hyperbola alike. The hyperbola's sector is long and thin; its area grows at exactly the circle's rate.
`);
    md(r`Why $\frac t2$? A point $(x(s), y(s))$ moving from $s = 0$ to $t$ sweeps a sector of area $\frac12 \int_0^t (x y' - y x')\,ds$. For the hyperbola the integrand is $\cosh^2 s - \sinh^2 s$:`);
    m("expand(cosh(s)*diff(sinh(s), s) - sinh(s)*diff(cosh(s), s))");
    m("integrate(1, s, 0, t)/2");
    md(r`For the circle it is $\cos^2 s + \sin^2 s$, which is $1$ too, the circle's own equation (the engine leaves it written that way):`);
    m("expand(cos(s)*diff(sin(s), s) - sin(s)*diff(cos(s), s))");
    sec("Derivatives with no minus sign");
    md(r`The circle's point $e^{it}$ has velocity $i e^{it}$: the radius turned a quarter, so $\cos' = -\sin$ and $\sin' = \cos$. Differentiate the hyperbola's point instead.`);
    md(r`
> [!try]
> Predict first: differentiate $\frac{e^x + e^{-x}}{2}$ term by term. Which function comes out, and with what sign? The cells check your answer by subtracting it.
`);
    m("diff(cosh(x), x) - sinh(x)", { work: true });
    m("diff(sinh(x), x) - cosh(x)");
    sc(r`
clock t from -1.2 to 0.6
view -1.4, 2.8, -1.8, 2.4
H = curve(cosh(s) + i*sinh(s), s, -1.7, 1.7) faint color 3
K = line(0, 1 + i) dashed color 6
P = point(cosh(t) + i*sinh(t)) thick color 3
R = arrow(0, P) color 3
M = arrow(0, sinh(t) + i*cosh(t)) dashed color 4
Vel = arrow(P, cosh(t) + sinh(t) + i*(sinh(t) + cosh(t))) thick color 4
> show H, P, R | The point $(\cosh t, \sinh t)$ and its position arrow.
> show Vel; play t to 0.6 in 4s | Its velocity (pink) is $(\sinh t, \cosh t)$. The circle's velocity is its radius turned a quarter; this one is at right angles to the radius only at the vertex, $t = 0$.
> show K, M | It is the position with $x$ and $y$ swapped: its mirror image in the line $y = x$ (dashed, from $0$). Reflecting has no minus sign, and neither do $\cosh' = \sinh$ and $\sinh' = \cosh$.
> play t to -0.9 in 4s | The velocity's tip runs along that line: it is at $(\cosh t + \sinh t)(1, 1) = e^t (1, 1)$.
`);
    sec("The circle, turned by i");
    md(r`
> [!intuition] cos is cosh at an imaginary argument
> Put $it$ into the definition: $\cosh(it) = \frac{e^{it} + e^{-it}}{2}$, and Euler's formula turns that into $\cos t$; likewise $\sinh(it) = i \sin t$. Put $x = \cos t$ and $y = i \sin t$ into the hyperbola's $x^2 - y^2 = 1$ and it becomes the circle's $\cos^2 t + \sin^2 t = 1$: the circle is the hyperbola with $y$ made imaginary.
`);
    m("exptotrig(cosh(i*t))", { work: true });
    m("expand(exptotrig(sinh(i*t)))");
    md(r`A chain hanging between two posts takes the shape of $\cosh$, stretched to $a \cosh(x/a)$ for some $a$: the **catenary**. Near the bottom $\cosh x$ is almost the parabola $1 + \frac{x^2}{2}$, and then it climbs away from it, exponentially:`);
    m("plot([cosh(x), 1 + x^2/2], x, -3, 3)");
    ex("diff(cosh(3x), x)", r`Differentiate $\cosh(3x)$.`, [r`$\cosh' = \sinh$, with no minus sign.`, r`The chain rule: times the inner derivative, $3$.`]);
    ex("sinh(x)", r`Invent it: $\sin$ is the function with $f'' = -f$, $f(0) = 0$ and $f'(0) = 1$. Which function has $f'' = f$, $f(0) = 0$ and $f'(0) = 1$?`, [
      r`Take the minus sign away: look among $\cosh$ and $\sinh$, whose derivatives have none.`,
      r`$\sinh 0 = 0$ and $\sinh' 0 = \cosh 0 = 1$.`,
    ], { hide: true });
    ex("cosh(0)", r`What is $\cosh 0$, the $x$-coordinate of the point $t = 0$ on the hyperbola?`, [r`$e^0 = 1$.`], { hide: true });
    ex("expand(cosh(2x) - (cosh(x)^2 + sinh(x)^2))", r`Check the double-angle formula $\cosh 2x = \cosh^2 x + \sinh^2 x$: what is the difference of the two sides?`, [r`Write everything in $e^{x}$ and expand.`], { hide: true });
    md(r`
> [!summary]
> Factor $x^2 - y^2$ as the circle's equation factors over $\mathbb{C}$, and $\cosh$ and $\sinh$ fall out: the even and odd parts of $e^x$. The point $(\cosh t, \sinh t)$ walks the hyperbola $x^2 - y^2 = 1$ as $(\cos t, \sin t)$ walks the circle, with $t$ twice the area swept on both; its velocity is its mirror image, so $\cosh' = \sinh$ and $\sinh' = \cosh$; and $\cosh(it) = \cos t$, $\sinh(it) = i \sin t$. Next, back on the real line: how well does a tangent line stand in for its curve, and what does the derivative of the derivative say about the curve's shape?
`);
  });

  add("05-tangent-lines.chalk", "Tangent lines and the second derivative", "The tangent line as the best straight stand-in for a curve, estimates from it, and the second derivative as how fast the curve bends away.", ({ sec, md, m, ex, sc }) => {
    sec("Tangent lines and the second derivative");
    md(r`
> [!goal]
> Use the tangent line as a stand-in for a curve near a point, see why it is the best straight line there, and read the curve's bending from the second derivative.
`);
    md(r`Back on the real line, with one curve and one point. Without a calculator: what is $\sqrt{4.1}$? You know $\sqrt 4 = 2$, and $4.1$ is close to $4$. Zoomed in near $4$, the graph of $\sqrt x$ looks like a line (lesson 1), so follow the line instead of the curve.`);
    md(r`
> [!try]
> The slope of $\sqrt x = x^{1/2}$ at $4$ is $\frac12 \cdot 4^{-1/2} = \frac14$. Moving $0.1$ to the right, a line of that slope rises $0.1 \cdot \frac14$. Estimate $\sqrt{4.1}$ before the next cells do.
`);
    m("subst(diff(sqrt(x), x), x, 4)", { work: true });
    m("2 + subst(diff(sqrt(x), x), x, 4)*(4.1 - 4)");
    m("N(sqrt(4.1))");
    md(r`The estimate $2.025$ is off by less than $0.0002$. The line it used, through the point with the curve's slope there, is the tangent line.`);
    md(r`
> [!definition] Tangent line
> The tangent line to $y = f(x)$ at $x = a$ is $y = f(a) + f'(a)\,(x - a)$: the line through $(a, f(a))$ with the curve's slope there.
`);
    sec("The tangent line");
    m("let f = x^3 - 3x");
    m("diff(f, x)");
    m("let a = 2", { slider: [-2, 2, 1] });
    m("let s = subst(diff(f, x), x, a)");
    m("let t = subst(f, x, a) + s*(x - a)");
    m("plot([f, t], x, -2.5, 2.5)");
    md(r`
> [!try]
> Drag ‹a›. At which points is the tangent flat? Predict first. There $f'(a) = 3a^2 - 3 = 0$, so $a = \pm 1$: the top of the hump and the bottom of the dip.
`);
    sec("Why this line and not another");
    md(r`Many lines pass through $(2, f(2)) = (2, 2)$. What makes the tangent, $y = 2 + 9(x - 2)$, the best? Measure the gap between curve and line a distance $h$ from the point:`);
    m("expand(subst(f - (2 + 9*(x - 2)), x, 2 + h))");
    md(r`The gap is $6h^2 + h^3$: no term in $h$ alone. Halve $h$ and the gap falls to about a quarter. Tilt the line, to slope $8$ say, and the gap gets an $h$ term:`);
    m("expand(subst(f - (2 + 8*(x - 2)), x, 2 + h))");
    md(r`For small $h$ the $h$ term is far larger than the others, so this gap shrinks only in proportion to $h$. Any slope but $9$ leaves an $h$ term, $(9 - \text{slope})\,h$; only the tangent's gap shrinks faster than $h$. That is the sense in which it is the best straight-line approximation near the point, and why the estimate of $\sqrt{4.1}$ was so close.`);
    sec("How the slope changes");
    md(r`The $6h^2$ is the curve bending away from its tangent. Bending is the slope changing, so watch the slope: roll the tangent along the curve.`);
    sc(r`
clock a from -1.7 to 1.7
view -2.4, 2.4, -3, 3
G = graph(x^3 - 3*x, x, -2.3, 2.3) color 2
P = point(a + i*(a^3 - 3*a)) thick color 1
T = segment(a + i*(a^3 - 3*a) - 0.7*(1 + i*(3*a^2 - 3)), a + i*(a^3 - 3*a) + 0.7*(1 + i*(3*a^2 - 3))) thick color 1
> show G, P, T | The curve $y = x^3 - 3x$ and its tangent line at a point.
> play a to 0 in 5s | Roll the point to the right. The tangent turns clockwise: its slope falls, from about $5.7$ to $-3$. The curve bends down, and the tangent lies above it.
> play a to 1.7 in 5s | At $x = 0$, where the bending switches, the tangent crosses the curve. Past it the tangent turns back the other way: the slope rises again. The curve bends up, and the tangent lies below it.
`);
    md(r`How fast the slope changes is the derivative of the derivative, the **second derivative** $f''$. ‹diff(f, x, 2)› differentiates twice. Before you open the work: the slope falls left of $0$ and rises right of it, so what sign should $f''$ have on each side?`);
    m("diff(f, x, 2)", { work: true });
    md(r`
> [!definition] Second derivative, bending
> $f''$ is the derivative of $f'$: the rate at which the slope changes. Where $f'' > 0$ the slope rises and the curve bends up, lying above its tangents; where $f'' < 0$ it bends down, below them.
`);
    md(r`Here $f''(x) = 6x$: the curve bends down for $x < 0$, around the hump, and up for $x > 0$, around the dip. And at $x = 2$, $f''(2) = 12$, half of which is the $6$ in the gap $6h^2$: the second derivative says how fast the curve leaves its tangent.`);
    ex("subst(diff(x^2, x), x, 3)", r`What is the slope of $y = x^2$ at $x = 3$?`, [
      r`The slope is the derivative, $2x$, at $x = 3$.`,
    ], { hide: true });
    ex("3 + subst(diff(sqrt(x), x), x, 9)*(9.6 - 9)", r`Estimate $\sqrt{9.6}$ with the tangent line of $\sqrt x$ at $x = 9$. Give it as a decimal.`, [
      r`$\sqrt 9 = 3$, and the slope there is $\frac{1}{2\sqrt 9} = \frac16$.`,
      r`Follow the tangent $0.6$ to the right: $3 + 0.6 \cdot \frac16$.`,
    ], { hide: true });
    ex("diff(x^4, x, 2)", r`Find the second derivative of $x^4$.`, [
      r`Differentiate twice: $x^4 \to 4x^3 \to \dots$`,
    ]);
    ex("subst(diff(f, x, 2), x, 1)", r`For the $f$ above, what is $f''(1)$?`, [
      r`$f''(x) = 6x$ (the cell above shows it).`,
    ], { hide: true });
    ex("diff(sin(x), x, 2)", r`Find the second derivative of $\sin x$. Predict first: on an arch where $\sin x > 0$, which way does the wave bend, so what sign has $f''$ there?`, [
      r`The arches above the axis bend down, so $f'' < 0$ where $\sin x > 0$.`,
      r`$(\sin x)' = \cos x$ and $(\cos x)' = -\sin x$.`,
    ]);
    md(r`
> [!summary]
> Near a point a smooth curve is nearly its tangent line, $y = f(a) + f'(a)(x - a)$: the only line whose gap shrinks faster than the distance. The second derivative is how fast the slope changes: the curve bends up where $f'' > 0$ and down where $f'' < 0$. So far: given a function, find its rate of change. Next, the other way round: given the rate, find the function.
`);
  });

  add("06-antiderivatives.chalk", "Antiderivatives, checked", "Differentiation run backwards: guess a function with the given derivative, then check it by differentiating, as the engine does; substitution and parts as the chain and product rules undone.", ({ sec, md, m, ex }) => {
    sec("Antiderivatives, checked");
    md(r`
> [!goal]
> Run differentiation backwards: given a rate, find a function that has it, and check the answer by differentiating it.
`);
    md(r`Which function has derivative $x^3$? There is no formula to apply yet, only the rules for going forwards. So guess, and check.`);
    md(r`
> [!try]
> The power rule lowers a power by one, so a guess is $x^4$. Differentiate it: how far off is it, and how do you fix it?
`);
    m("diff(x^4, x)");
    m("diff(x^4/4, x)");
    md(r`$x^4$ gives four times too much; $\frac{x^4}{4}$ is right. That is the whole method: guess, differentiate, fix the guess.`);
    md(r`
> [!definition] Antiderivative
> $F$ is an antiderivative of $f$ when $F' = f$. Adding a constant changes no slope, so $\frac{x^4}{4} + 1$ works too; on an interval any two antiderivatives differ by a constant, since a function with derivative $0$ there is constant. The engine gives one and leaves out the $+\,C$.
`);
    sec("Guess and check, by the engine");
    md(r`‹integrate(f, x)› works the same way. A few textbook rules make the guess; then, whatever made it, the engine differentiates the guess and answers only if the integrand comes back. Open the work: the guess, ‹Power rule for integrals›, then ‹Check by differentiating›.`);
    m("integrate(x^3, x)", { work: true });
    m("integrate(3x^2 + 2x + 1, x)");
    md(r`Most of the guessing rules (powers, sums, constant factors, the table of $\sin$, $\cos$, $e^x$) are proved in Lean as well. The two below, substitution and integration by parts, are not: their steps are marked **checked** (a hollow dot), and for them the check by differentiating is the proof.`);
    sec("Substitution: the chain rule backwards");
    md(r`Which function has derivative $2x\cos(x^2)$? You have seen this shape before: lesson 2 made it as the derivative of $\sin(x^2)$, the outer derivative $\cos(x^2)$ times the inner derivative $2x$.`);
    md(r`
> [!try]
> Predict the engine's answer, then open its work and find the inner function it chose.
`);
    m("integrate(2x*cos(x^2), x)", { work: true });
    md(r`
> [!theorem] Substitution
> $\int f(g(x))\, g'(x)\, dx = F(g(x))$ where $F' = f$: the chain rule, read backwards. The sign to look for is an inner function with its derivative standing beside it.
`);
    md(r`Without the inner derivative there is nothing to undo. $e^{x^2}$ has an antiderivative (the area under it, next lesson), but none that can be written with powers, $e^x$, $\ln$ and the trigonometric functions, so every guess fails, and the engine says so:`);
    m("integrate(exp(x^2), x)");
    sec("By parts: the product rule backwards");
    md(r`Which function has derivative $x e^x$? Guess $x e^x$ itself, and differentiate:`);
    m("diff(x*exp(x), x)");
    md(r`The product rule gives the wanted $x e^x$, plus an extra $e^x$. Take the extra away: subtract a function whose derivative is $e^x$, which is $e^x$ itself.`);
    m("diff(x*exp(x) - exp(x), x)");
    md(r`
> [!theorem] Integration by parts
> $\int u\, dv = uv - \int v\, du$: the product rule, read backwards. Above, $u = x$ and $dv = e^x\,dx$: $uv = x e^x$ was the first guess, and $\int v\,du = \int e^x\,dx$ the extra taken away.
`);
    m("integrate(x*exp(x), x)", { work: true });
    md(r`
> [!mistake]
> An antiderivative is not unique: $x^4$ and $x^4 + 1$ both have derivative $4x^3$. The exercises compare answers exactly, so give them **without** the $+\,C$.
`);
    ex("integrate(4x^3, x)", r`Find an antiderivative of $4x^3$.`, [r`Which power has derivative $4x^3$?`]);
    ex("integrate(cos(3x), x)", r`Find an antiderivative of $\cos 3x$: guess, differentiate, fix.`, [
      r`$\sin 3x$ is close: its derivative is $3\cos 3x$.`,
      r`Divide by the inner derivative $3$.`,
    ]);
    ex("integrate(2x*exp(x^2), x)", r`Find an antiderivative of $2x\,e^{x^2}$.`, [r`Substitute $u = x^2$: then $du = 2x\,dx$.`]);
    ex("integrate(x*cos(x), x)", r`Find an antiderivative of $x \cos x$.`, [
      r`Guess $x \sin x$ and differentiate it: what extra term appears?`,
      r`By parts, with $u = x$ and $dv = \cos x\,dx$: $uv - \int v\,du = x \sin x - \int \sin x\,dx$.`,
    ]);
    md(r`
> [!summary]
> Integration is guessing; differentiation is checking. Substitution undoes the chain rule and parts undoes the product rule, and some functions, like $e^{x^2}$, have no antiderivative built from the usual functions. Why run differentiation backwards at all? Because of area: the next lesson.
`);
  });

  add("07-definite-integrals.chalk", "Area and the fundamental theorem", "The area under a curve from rectangles, then exactly: the area so far grows at the rate of the curve's height, so it is an antiderivative.", ({ sec, md, m, ex, sc }) => {
    // the right Riemann rectangles of x^2 on [0, 1] with n strips, filled: a scene's script lines
    const rects = (n, tag, color) => {
      const lines = [], names = [];
      for (let k = 1; k <= n; k++) {
        const h = `${k * k}/${n * n}*i`;
        lines.push(`${tag}${k} = poly(${k - 1}/${n}, ${k}/${n}, ${k}/${n} + ${h}, ${k - 1}/${n} + ${h}) color ${color}`);
        names.push(`${tag}${k}`);
      }
      return { lines: lines.join("\n"), names: names.join(", ") };
    };
    // the region under x^2 from 0 to `to`, as a polygon through points of the curve
    // the j-th arch of the sine wave, from j*pi to (j + 1)*pi, as a polygon through points of the curve
    const arch = (j, n = 16) => Array.from({ length: n + 1 }, (_, k) => `pi*${j * n + k}/${n} + i*sin(pi*${j * n + k}/${n})`).join(", ");
    const under = (to, n = 16) => `poly(0, ${Array.from({ length: n }, (_, k) => `${k + 1}*${to}/${n} + i*(${k + 1}*${to}/${n})^2`).join(", ")}, ${to})`;
    const r5 = rects(5, "A", 1), r10 = rects(10, "B", 4), r20 = rects(20, "C", 5);
    sec("Area and the fundamental theorem");
    md(r`
> [!goal]
> Find the area under a curve: first approximately, with rectangles, then exactly, from an antiderivative, and see why an antiderivative gives it.
`);
    md(r`What is the area under $y = x^2$ from $0$ to $1$? Geometry has formulas for rectangles and triangles, not for a curved edge. It is less than $\frac12$, the triangle under the diagonal $y = x$, since the curve stays below the diagonal. Guess a number before reading on.`);
    sec("Rectangles");
    md(r`Rectangles we can add. Cut the region into strips, and replace each strip by a rectangle as tall as the curve at the strip's right edge:`);
    sc(`
clock t from 0 to 1
view -0.1, 1.15, -0.1, 1.1
F = graph(x^2, x, 0, 1) thick color 2
U = ${under(1)} color 2
${r5.lines}
${r10.lines}
${r20.lines}
> show F, U | The curve $y = x^2$ from $0$ to $1$, and the area under it: the number we want.
> show ${r5.names} | Five strips of width $\\frac15$; the $k$-th rectangle is $(k/5)^2$ tall. Each one pokes above the curve, so together they are too big.
> hide ${r5.names}; show ${r10.names} | Ten strips: the slivers above the curve are thinner, and the total is closer.
> hide ${r10.names}; show ${r20.names} | Twenty: the slivers thin again. Each doubling of the strips about halves what pokes out.
`);
    md(r`Five rectangles of width $\frac15$ and heights $\left(\frac15\right)^2, \left(\frac25\right)^2, \dots, \left(\frac55\right)^2$. ‹sum(f, k, a, b)› adds $f$ for $k = a, a + 1, \dots, b$:`);
    m("sum(k^2, k, 1, 5)", { work: true });
    m("sum((k/5)^2 / 5, k, 1, 5)");
    md(r`$\frac{11}{25} = 0.44$: too big, as the picture said. More strips poke out less.`);
    md(r`
> [!definition] Right Riemann sum, definite integral
> Cut $[0, 1]$ into $n$ strips of width $\frac1n$ and stand a rectangle of height $f(\frac kn)$ on the $k$-th: the area of the rectangles is $\displaystyle\sum_{k=1}^{n} f\!\left(\tfrac kn\right) \tfrac1n$. For a continuous $f$ these sums approach a single number as $n$ grows: the **definite integral** $\int_0^1 f(x)\,dx$, the area under the curve. On $[a, b]$ it is the same, with strips of width $\frac{b - a}{n}$.
`);
    m("let n = 10", { slider: [1, 60, 1] });
    m("let R = sum((k/n)^2 / n, k, 1, n)");
    m("N(R)");
    md(r`
> [!try]
> Drag ‹n›. The sum is an exact fraction for every $n$, and its decimal falls toward a number from above: the rectangles stand above the curve. Which number? Even at $n = 60$ it is still $0.34\ldots$, so the sums alone are slow to say.
`);
    sec("The area so far");
    md(r`For the exact value, change the question: not the area up to $1$, but the area up to any $x$. Call it $A(x)$, the area so far. How fast does it grow as $x$ moves?`);
    sc(r`
clock X from 0.6 to 1.5
view -0.1, 1.6, -0.15, 2.4
F = graph(x^2, x, 0, 1.5) color 2
LF = label(0.6 + 1.6*i, "f(x) = x^2") color 2
U = ${under("X")} color 2
A = graph(x^3/3, x, 0, X) thick color 1
P = point(X + i*X^3/3) color 1
LA = label(P, "A(x)") color 1
S = poly(X, X + 0.1, X + 0.1 + i*X^2, X + i*X^2) color 3
> show F, LF, U | The curve $y = x^2$, and the region under it from $0$ to $x$.
> show A, P, LA; play X to 1.5 in 5s | Move $x$ and plot the area so far, $A(x)$, as it grows.
> show S; play X to 1 in 3s | Push $x$ on by $dx$: the area gains a thin strip, of height $f(x)$ and width $dx$. So $dA \approx f(x)\,dx$: the slope of $A$ is $f$.
`);
    md(r`Push $x$ on by $dx$ and $A$ grows by a strip of height $f(x)$ and width $dx$, area about $f(x)\,dx$ (the sliver between the strip's top and the curve is smaller still, of the order of $dx^2$). So $dA \approx f(x)\,dx$: the slope of the area so far is the height of the curve, $A' = f$. The area so far is an antiderivative, and lesson 6 finds those.`);
    md(r`For $f = x^2$: $A(x) = \frac{x^3}{3} + C$, and $A(0) = 0$, since there is no area yet, so $C = 0$ and the area up to $1$ is $\frac13$. Any antiderivative $F$ gives the same difference $F(1) - F(0)$: the $C$ cancels.`);
    md(r`
> [!theorem] Fundamental theorem of calculus
> If $f$ is continuous on $[a, b]$ and $F' = f$ there, then $\displaystyle\int_a^b f(x)\,dx = F(b) - F(a)$.
`);
    md(r`‹integrate(f, x, a, b)› finds a checked antiderivative, then evaluates it at the bounds. Step through it:`);
    m("integrate(x^2, x, 0, 1)", { step: 0 });
    md(r`$\frac13 = 0.333\ldots$: the number the Riemann sums were falling toward.`);
    sec("Signed area");
    md(r`One arch of the sine wave, from $0$ to $\pi$, has area exactly $2$:`);
    m("integrate(sin(x), x, 0, pi)");
    md(r`
> [!mistake]
> Twice the interval is not twice the area. From $0$ to $2\pi$ the second arch lies below the axis, where $f < 0$: the strips $f(x)\,dx$ count as negative, and the two arches cancel. A definite integral is a *signed* area.
`);
    sc(r`
view -0.3, 6.6, -1.3, 1.3
G = graph(sin(x), x, 0, 2pi) thick color 2
P = poly(${arch(0)}) color 1
N = poly(${arch(1)}) color 4
LP = label(pi/2 + 0.4*i, "+2") color 1
LN = label(3*pi/2 - 0.5*i, "-2") color 4
> show G, P, LP | From $0$ to $\pi$ the arch is above the axis: its strips $f(x)\,dx$ are positive, and it counts $+2$.
> show N, LN | From $\pi$ to $2\pi$ it is below: its strips are negative, and it counts $-2$. Together, $0$.
`);
    m("integrate(sin(x), x, 0, 2pi)");
    ex("integrate(x, x, 0, 2)", r`Evaluate $\displaystyle\int_0^2 x\,dx$. (Check it against the triangle it is the area of.)`, [r`An antiderivative is $\frac{x^2}{2}$; evaluate at $2$ and at $0$.`]);
    ex("integrate(x^2, x, 1, 3)", r`Evaluate $\displaystyle\int_1^3 x^2\,dx$.`, [r`$F(x) = \frac{x^3}{3}$; the answer is $F(3) - F(1)$.`]);
    ex("integrate(x^3, x, 0, 1)", r`Invent it: what is the area under $y = x^3$ from $0$ to $1$? Find the area-so-far function first.`, [
      r`$A' = x^3$ and $A(0) = 0$.`,
      r`$A(x) = \frac{x^4}{4}$; the area is $A(1)$.`,
    ], { hide: true });
    ex("sum(2k - 1, k, 1, 6)", r`Add the first six odd numbers, $1 + 3 + 5 + \dots + 11$.`, [
      r`Try $1$, then $1 + 3$, then $1 + 3 + 5$: what do the totals have in common?`,
      r`Lesson 1's growing square: from side $k - 1$ to side $k$ it gains two strips and a corner, $2(k - 1) + 1 = 2k - 1$ unit squares.`,
    ], { hide: true });
    md(r`
> [!summary]
> Area is the number rectangle sums approach. The area so far grows at the rate of the curve's height, so it is an antiderivative, and the area from $a$ to $b$ is $F(b) - F(a)$, signed. Slope and area undo each other: that is the fundamental theorem, and the two halves of this course are one subject.
`);
  });
});

// ---------------------------------------------------------------------------------------------------
course("linear-algebra", "Linear algebra: vectors, matrices and systems",
  "Vectors as arrows and as lists, matrices as moves of the plane, solving systems by elimination with verified row operations, the determinant as the factor by which area scales, and change of basis and eigenvectors.",
  "Linear algebra", (add, app) => {

  add("01-vectors.chalk", "Vectors: arrows, lists and the dot product", "Adding arrows tip to tail, stretching them, reaching every point with two of them, length, and the dot product as a shadow.", ({ sec, md, m, ex, sc }) => {
    sec("Vectors: arrows, lists and the dot product");
    md(r`
> [!goal]
> Add and stretch vectors, as arrows and as lists; reach any point by combining two of them; and see why multiplying entries and adding measures how far two vectors point the same way.
`);
    md(r`Walk 3 steps east and 1 north, then 1 east and 2 north. Where are you? Each walk is an arrow, a **vector**: a length and a direction, wherever it starts. So the question is how to add two arrows.`);
    sc(r`
clock t from 0 to 1
view -0.5, 5, -0.5, 3.6
U = arrow(0, [3, 1]) thick color 3
LU = label([3, 1], "u") color 3
V = arrow(0, [1, 2]) thick color 4
LV = label([1, 2], "v") color 4
W = arrow(t*[3, 1], t*[3, 1] + [1, 2]) color 4
S = arrow(0, [4, 3]) thick color 1
LS = label([4, 3], "u + v") color 1
> show U, LU, V, LV | Two walks: $u$, three east and one north, and $v$, one east and two north.
> show W; play t to 1 in 2s | Do one, then the other: slide $v$, without turning it, until it starts where $u$ ends.
> show S, LS | The sum $u + v$ is where you end up, tip to tail: $(4, 3)$. The east steps add, $3 + 1$, and the north steps add, $1 + 2$.
`);
    md(r`So an arrow from $0$ is recorded by where its tip lands, a list of numbers in brackets, ‹[3, 1]›, and adding arrows tip to tail is adding lists entry by entry. Arrow or list, it is one object seen two ways: the arrow to think with, the list to compute with.`);
    m("[3, 1] + [1, 2]", { work: true });
    md(r`Three entries make an arrow in space; any number of entries make a list that no picture shows, but the arithmetic is the same.`);
    m("[1, 2, 3] + [4, -1, 2]");
    sec("Stretching");
    md(r`Doubling an arrow should double its length and keep its direction: two copies, tip to tail. As lists, $u + u$ doubles every entry. Any number $c$ works the same way, and a negative one turns the arrow round:`);
    sc(r`
clock c from -1.5 to 2
view -5, 7, -2, 3
U = arrow(0, [3, 1]) faint color 3
P = point(c*[3, 1]) color 1
C = arrow(0, P) thick color 1
LC = label(P, "c\,u") color 1
K = value(c, "c = ")
> show U; play c to 1 in 0.6s | The arrow $u = (3, 1)$.
> show C, P, LC, K | $c\,u$ with $c = 1$: $u$ itself.
> play c to 2 in 2s | $c = 2$: twice as long, the same direction.
> play c to 0.5 in 2s | $c = \frac12$: half as long.
> play c to -1.5 in 3s | Through $c = 0$ and out the other side: a negative $c$ points the arrow backwards.
`);
    m("2*[3, 1]");
    m("-[3, 1]");
    sec("Combining two arrows");
    md(r`Stretch $u$ by $a$ and $v$ by $b$, then add: $a\,u + b\,v$ is a **linear combination** of $u$ and $v$. Which points can you reach this way? Drag ‹a› and ‹b›: the path walks $a\,u$ from $0$, then $b\,v$, and the small circle is the point $(5, 5)$.`);
    m("let a = 1", { slider: [-4, 4, 0.5] });
    m("let b = 1", { slider: [-4, 4, 0.5] });
    m("plot([t*a*(3 + i), a*(3 + i) + t*b*(1 + 2i), 5 + 5i + 0.15*exp(2*pi*i*t)], t, 0, 1)");
    m("a*[3, 1] + b*[1, 2]");
    md(r`
> [!try]
> Reach the circle. Then try $(1, 7)$, or a point of your own.
`);
    md(r`Every point can be reached, and a picture says why:`);
    sc(r`
clock t from 0 to 1
view -3, 7, -1.5, 6
let M = [3, 1 + 5*t; 1, 2]
G0 = grid([1, 0; 0, 1]) faint color 6
G = grid(M) color 2
U = arrow(0, [3, 1]) thick color 3
LU = label([3, 1], "u") color 3
V = arrow(0, M*[0; 1]) thick color 4
LV = label(M*[0; 1], "v") color 4
P = point([5, 5]) color 1
W1 = arrow(0, [3, 1]) color 1
W2 = arrow([3, 1], [5, 5]) color 1
> show U, LU, V, LV | $u = (3, 1)$ and $v = (1, 2)$, on the square grid of whole steps east and north.
> show G | Their stretched copies, $a\,u + b\,v$ for whole numbers $a$ and $b$, lay a slanted grid over the whole plane, as whole steps east and north lay the square one. Every point lies in some cell of it, and fractions of $u$ and $v$ reach inside the cell.
> show P, W1, W2 | The circle's point $(5, 5)$ is a corner: $1\,u + 2\,v$.
> hide P, W1, W2; play t to 1 in 4s | Now swing $v$ round to $(6, 2) = 2u$. The cells flatten, and at the end every combination lies on the line through $u$: no point off it can be reached.
`);
    md(r`So two arrows reach every point exactly when they do not lie along one line through $0$. Finding $a$ and $b$ for a given point means solving two equations at once, which is lesson 3.`);
    sec("Length");
    md(r`How long is $(3, 4)$? It is the long side of a right triangle with legs $3$ and $4$, so by Pythagoras it is $\sqrt{3^2 + 4^2} = 5$. In space, Pythagoras twice gives $\sqrt{v_1^2 + v_2^2 + v_3^2}$. ‹norm› computes it.`);
    m("norm([3, 4])", { work: true });
    m("norm([1, 2, 3])");
    sec("How far does one arrow point along another?");
    md(r`How much do two arrows agree in direction? Make it a length. Take a direction, given by a unit arrow $\hat u$ (length $1$), and shine a light at right angles to its line: any arrow $v$ casts a **shadow** on the line.`);
    sc(r`
clock w from 0 to 2pi
view -2.6, 2.6, -2.2, 2.2
let u = [cos(0.5), sin(0.5)]
let v = [2*cos(w + 0.5), 2*sin(w + 0.5)]
K = line(0, u) faint color 6
U = arrow(0, u) thick color 5
LU = label(u, "\hat u") color 5
V = arrow(0, v) color 4
LV = label(v, "v") color 4
S = arrow(0, 2*cos(w)*u) thick color 1
D = segment(v, 2*cos(w)*u) dashed color 1
H = value(2*cos(w), "\text{shadow} = ")
> show K, U, LU | A direction: the unit arrow $\hat u$ and its line.
> show V, LV, S, D, H | An arrow $v$ of length $2$, and its shadow on the line: how far $v$ goes in the direction $\hat u$. Along $\hat u$, the shadow is all of $v$.
> play w to pi/2 in 3s | As $v$ turns away from $\hat u$ the shadow shrinks; at a right angle it is $0$.
> play w to pi in 3s | Past a right angle the shadow points backwards: count its length as negative, down to $-2$.
> play w to 2pi in 4s | All the way round.
`);
    md(r`For the direction $\hat{\imath} = (1, 0)$, east, the shadow of $(v_1, v_2)$ is just its first entry, $v_1$. For a slanted direction $\hat u = (u_1, u_2)$, two facts do all the work.`);
    md(r`First, shadows respect the arithmetic above: arrows tip to tail cast shadows tip to tail, and a stretched arrow casts a stretched shadow. Since $v = v_1 \hat{\imath} + v_2 \hat{\jmath}$, where $\hat{\jmath} = (0, 1)$, the shadow of $v$ is $v_1$ times the shadow of $\hat{\imath}$ plus $v_2$ times the shadow of $\hat{\jmath}$. Second, a symmetry:`);
    sc(r`
view -0.3, 1.45, -0.3, 1
let u = [cos(0.6), sin(0.6)]
K = line(0, u) faint color 6
F = line(0, [cos(0.3), sin(0.3)]) dashed color 6
I = arrow(0, [1, 0]) color 3
LI = label([1, 0], "\hat{\imath}") color 3
U = arrow(0, u) color 5
LU = label(u, "\hat u") color 5
SU = segment(u, [cos(0.6), 0]) dashed color 5
HU = arrow(0, [cos(0.6), 0]) thick color 5
SI = segment([1, 0], cos(0.6)*u) dashed color 3
HI = arrow(0, cos(0.6)*u) thick color 3
> show K, I, LI, U, LU | Two unit arrows: $\hat{\imath}$, and the direction $\hat u = (u_1, u_2)$.
> show SU, HU | The shadow of $\hat u$ on $\hat{\imath}$'s line is its first entry, $u_1$.
> show F, SI, HI | The shadow of $\hat{\imath}$ on $\hat u$'s line. Fold the picture along the dashed line, halfway between the two arrows: $\hat{\imath}$ and $\hat u$ swap places, and so do their lines and the two shadows. So this one is $u_1$ long too.
`);
    md(r`So the shadow of $\hat{\imath}$ on the direction $\hat u$ is $u_1$, and likewise the shadow of $\hat{\jmath}$ is $u_2$. Put together, the shadow of $v$ is $u_1 v_1 + u_2 v_2$: multiply the entries and add.`);
    md(r`
> [!definition] Dot product
> $u \cdot v = u_1 v_1 + u_2 v_2 + \cdots$, over all the entries. For a unit arrow $\hat u$, $\hat u \cdot v$ is the signed length of $v$'s shadow on $\hat u$'s line. Stretching $u$ stretches the product, so for any $u \ne 0$, $u \cdot v = \lVert u \rVert$ times that shadow; and $v \cdot v = \lVert v \rVert^2$.
`);
    m("dot([3, 4], [1, 0])");
    md(r`
> [!try]
> $(1, 2)$ and $(2, -1)$ are at right angles. Predict their dot product before stepping through it.
`);
    m("dot([1, 2], [2, -1])", { step: 0 });
    md(r`
> [!theorem] Angle
> For nonzero $u$ and $v$ at an angle $\theta$, the shadow of $v$ on $u$'s line is $\lVert v \rVert \cos\theta$ (the shadow scene's readout, $2\cos\theta$, was $\hat u \cdot v$), so $u \cdot v = \lVert u \rVert\, \lVert v \rVert \cos\theta$. The sign tells the angle apart: $u \cdot v$ is positive when $\theta$ is less than a right angle, $0$ exactly when $u$ and $v$ are perpendicular, and negative when $\theta$ is more.
`);
    md(r`Turned round, it measures angles: $\cos\theta = \dfrac{u \cdot v}{\lVert u \rVert\, \lVert v \rVert}$. For $u = (3, 1)$ and $v = (1, 2)$ it gives $\pi/4$, an eighth of a turn:`);
    m("N(arccos(dot([3, 1], [1, 2])/(norm([3, 1])*norm([1, 2]))))");
    m("N(pi/4)");
    md(r`
> [!mistake]
> The natural first guess multiplies entry by entry and stops there. That is ‹.*›, and it gives a vector, not a number: for the perpendicular pair above, $(2, -2)$, which says nothing about the angle by itself and changes if the axes are turned. The adding is what makes it a shadow: $2 + (-2) = 0$.
`);
    m("[1, 2] .* [2, -1]");
    ex("dot([1, 2, 3], [4, 5, 6])", r`Compute $(1, 2, 3) \cdot (4, 5, 6)$.`, [r`Multiply entry by entry and add: $1 \cdot 4 + 2 \cdot 5 + 3 \cdot 6$.`]);
    ex("norm([6, 8])", r`How long is the vector $(6, 8)$?`, [r`It is $(3, 4)$ stretched by $2$.`, r`$\sqrt{6^2 + 8^2}$.`], { hide: true });
    ex("dot([1, 3], [2, -1])", r`Is the angle between $(1, 3)$ and $(2, -1)$ more or less than a right angle? Compute their dot product: its sign answers it.`, [r`$1 \cdot 2 + 3 \cdot (-1)$.`, r`Negative means more than a right angle.`]);
    ex("dot([2, 3], [3, -2])", r`Compute $(2, 3) \cdot (3, -2)$. What does the answer say about the two vectors?`, [r`Zero means perpendicular.`]);
    ex("[-1, 4]", r`Find $a$ and $b$ with $a\,(3, 1) + b\,(1, 2) = (1, 7)$, with the sliders above or by hand. Answer with the two numbers as a list, $a$ first.`, [
      r`Compare entries: $3a + b = 1$ and $a + 2b = 7$.`,
      r`The first gives $b = 1 - 3a$; put that into the second.`,
    ], { hide: true });
    md(r`
> [!summary]
> A vector is an arrow and a list at once: arrows add tip to tail, lists add entry by entry, and the two are the same. Two arrows in different directions, stretched and added, reach every point of the plane. The dot product, multiply the entries and add, is the shadow of one arrow on the other's line, times the other's length: zero exactly when they are perpendicular.
>
> Every vector is a combination of the two unit arrows: $(x, y) = x\,\hat{\imath} + y\,\hat{\jmath}$. So what happens to every vector at once if you move $\hat{\imath}$ and $\hat{\jmath}$? That is lesson 2.
`);
  });

  add("02-matrices.chalk", "Matrices as moves of the plane", "A matrix records where the two unit arrows land; from that, where it sends any vector, and multiplying matrices as one move after another, in an order that matters.", ({ sec, md, m, ex, sc }) => {
    sec("Matrices as moves of the plane");
    md(r`
> [!goal]
> Read a matrix as a move of the plane, work out from its columns where it sends any vector, and multiply matrices as one move after another.
`);
    md(r`Move the whole plane: stretch it, turn it, slant it, but keep the grid lines straight, parallel and evenly spaced, and keep $0$ where it is. Such a move is called **linear**. How much do you need to write down to know where every point goes?`);
    sc(r`
clock t from 0 to 1
view -3.2, 3.8, -1.2, 3.8
let A = [2, -1; 1, 1]
let M = (1 - t)*[1, 0; 0, 1] + t*A
G0 = grid([1, 0; 0, 1]) faint color 6
G = grid(M) color 2
I = arrow(0, M*[1; 0]) thick color 3
LI = label(M*[1; 0], "\hat{\imath}") color 3
J = arrow(0, M*[0; 1]) thick color 4
LJ = label(M*[0; 1], "\hat{\jmath}") color 4
D1 = segment(M*[1; 0], M*[1; 1]) dashed color 4
D2 = segment(M*[1; 1], M*[1; 2]) dashed color 4
V = arrow(0, M*[1; 2]) color 1
LV = label(M*[1; 2], "v") color 1
> show D1, D2, V, LV | The grid, the unit arrows $\hat{\imath} = (1, 0)$ (green) and $\hat{\jmath} = (0, 1)$ (pink), and $v = (1, 2) = \hat{\imath} + 2\hat{\jmath}$: one step along $\hat{\imath}$, two along $\hat{\jmath}$.
> play t to 1 in 4s | Move the plane. The grid lines stay straight, parallel and evenly spaced, and $0$ stays put. $\hat{\imath}$ lands on $(2, 1)$ and $\hat{\jmath}$ on $(-1, 1)$.
> wait 1s | And $v$ is still one step along the new $\hat{\imath}$ and two along the new $\hat{\jmath}$: it lands on $(2, 1) + 2\,(-1, 1) = (0, 3)$.
`);
    md(r`Two arrows' worth. Every vector is $x\,\hat{\imath} + y\,\hat{\jmath}$, and a linear move keeps that recipe, so wherever $\hat{\imath}$ and $\hat{\jmath}$ land, $(x, y)$ lands on $x$ times the first landing spot plus $y$ times the second.`);
    md(r`So write down the two landing spots, side by side as columns: that table is a **matrix**. Rows are separated by ‹;›, so the columns read downwards: here $\hat{\imath}$ lands on $(2, 1)$ and $\hat{\jmath}$ on $(-1, 1)$.`);
    m("let A = [2, -1; 1, 1]");
    md(r`
> [!try]
> Before the next cell: where does $A$ send $(1, 2)$, written as a column ‹[1; 2]›? Use only the columns.
`);
    m("A*[1; 2]", { work: true });
    md(r`The same for any input $(x, y)$: $x$ times the first column plus $y$ times the second. That is the whole rule for a matrix times a vector, with nothing to memorise:`);
    m("x*[2; 1] + y*[-1; 1]");
    m("A*[x; y]");
    md(r`
> [!definition] Matrix times vector
> $\begin{pmatrix} a & b \\ c & d \end{pmatrix} \begin{pmatrix} x \\ y \end{pmatrix} = x \begin{pmatrix} a \\ c \end{pmatrix} + y \begin{pmatrix} b \\ d \end{pmatrix} = \begin{pmatrix} ax + by \\ cx + dy \end{pmatrix}$. Each entry of the answer is a row of the matrix dotted with the vector.
`);
    m("[a, b; c, d]*[x; y]");
    sec("Moves, read off their columns");
    md(r`To write down a move, ask where $\hat{\imath}$ and $\hat{\jmath}$ go. A quarter turn counterclockwise sends $\hat{\imath}$ to $(0, 1)$ and $\hat{\jmath}$ to $(-1, 0)$. A shear slides each point sideways by its height: $\hat{\imath}$ stays, and $\hat{\jmath}$ slides to $(1, 1)$.`);
    m("let R = [0, -1; 1, 0]");
    m("let S = [1, 1; 0, 1]");
    m("R*[3; 1]");
    m("S*[3; 1]");
    sec("One move after another");
    md(r`Shear, then turn. Where do $\hat{\imath}$ and $\hat{\jmath}$ end up?`);
    sc(r`
clock t from 0 to 2
view -2.8, 2.8, -0.8, 2.6
let S = [1, 1; 0, 1]
let Sh = (1 - t)*[1, 0; 0, 1] + t*S
let Tn = [cos(pi*(t - 1)/2), -sin(pi*(t - 1)/2); sin(pi*(t - 1)/2), cos(pi*(t - 1)/2)]*S
G0 = grid([1, 0; 0, 1]) faint color 6
G1 = grid(Sh) color 2
Q1 = poly(0, Sh*[1; 0], Sh*[1; 1], Sh*[0; 1]) color 1
I1 = arrow(0, Sh*[1; 0]) thick color 3
J1 = arrow(0, Sh*[0; 1]) thick color 4
G2 = grid(Tn) color 2
Q2 = poly(0, Tn*[1; 0], Tn*[1; 1], Tn*[0; 1]) color 1
I2 = arrow(0, Tn*[1; 0]) thick color 3
J2 = arrow(0, Tn*[0; 1]) thick color 4
> show G1, Q1, I1, J1 | The unit square on $\hat{\imath}$ (green) and $\hat{\jmath}$ (pink).
> play t to 1 in 2s | First the shear $S$: $\hat{\imath}$ stays put, $\hat{\jmath}$ slides over to $(1, 1)$.
> hide G1, Q1, I1, J1; show G2, Q2, I2, J2 | Then the quarter turn $R$, applied to wherever things are now.
> play t to 2 in 2s | $\hat{\imath}$ ends at $(0, 1)$ and $\hat{\jmath}$ at $(-1, 1)$: the columns of the combined move.
`);
    md(r`Each column of the combined move is $R$ applied to a column of $S$: the shear sent $\hat{\jmath}$ to $(1, 1)$, $S$'s second column, and the turn took it on from there. That is how matrices multiply. The combined move is written $RS$, with $S$ on the right, because it acts on a vector as $R(Sv)$: as in $f(g(x))$, the one written nearer the vector happens first.`);
    m("R*S", { work: true });
    m("R*(S*[3; 1])");
    m("(R*S)*[3; 1]");
    md(r`
> [!definition] Matrix product
> Column $j$ of $AB$ is $A$ times column $j$ of $B$: $AB$ is the move "$B$, then $A$". So its entry in row $i$, column $j$ is row $i$ of $A$ dotted with column $j$ of $B$, which is the quick way to compute it.
`);
    sec("The order matters");
    md(r`
> [!try]
> Now turn first, then shear. Predict where $\hat{\imath}$ lands before the scene plays: the turn sends it to $(0, 1)$, and then the shear slides it sideways by its height.
`);
    sc(r`
clock t from 0 to 2
view -2.8, 2.8, -0.8, 2.6
let R = [0, -1; 1, 0]
let S = [1, 1; 0, 1]
let Tn = [cos(pi*t/2), -sin(pi*t/2); sin(pi*t/2), cos(pi*t/2)]
let Sh = ((2 - t)*[1, 0; 0, 1] + (t - 1)*S)*R
G0 = grid([1, 0; 0, 1]) faint color 6
G1 = grid(Tn) color 2
Q1 = poly(0, Tn*[1; 0], Tn*[1; 1], Tn*[0; 1]) color 1
I1 = arrow(0, Tn*[1; 0]) thick color 3
J1 = arrow(0, Tn*[0; 1]) thick color 4
G2 = grid(Sh) color 2
Q2 = poly(0, Sh*[1; 0], Sh*[1; 1], Sh*[0; 1]) color 1
I2 = arrow(0, Sh*[1; 0]) thick color 3
J2 = arrow(0, Sh*[0; 1]) thick color 4
F = poly(0, [0, 1], [-1, 2], [-1, 1]) faint color 6
FI = arrow(0, [0, 1]) faint color 3
FJ = arrow(0, [-1, 1]) faint color 4
> show G1, Q1, I1, J1 | The same square; this time the turn comes first.
> play t to 1 in 2s | The quarter turn $R$: $\hat{\imath}$ goes to $(0, 1)$, $\hat{\jmath}$ to $(-1, 0)$.
> hide G1, Q1, I1, J1; show G2, Q2, I2, J2 | Then the shear $S$, which slides each point sideways by its height.
> play t to 2 in 2s | $\hat{\imath}$, at height $1$, slides to $(1, 1)$; $\hat{\jmath}$, at height $0$, stays at $(-1, 0)$.
> show F, FI, FJ | Faint: where shear-then-turn left the square. A different move.
`);
    md(r`
> [!mistake]
> With numbers the order of a product never matters, so the natural guess is $SR = RS$. The pictures already disagree, and so does the engine:
`);
    m("S*R");
    md(r`Some pairs do commute (two turns, for instance), but in general $AB \neq BA$.`);
    ex("[2, -1; 1, 1]*[3; -1]", r`Where does $A = \begin{pmatrix} 2 & -1 \\ 1 & 1 \end{pmatrix}$ send $(3, -1)$? Work it out from the columns, then type it as a column, ‹[p; q]›.`, [
      r`$3$ times the first column minus the second: $3\,(2, 1) - (-1, 1)$.`,
    ]);
    ex("[0, 1; 1, 0]", r`Invent it: write the matrix of the mirror in the line $y = x$, which swaps $\hat{\imath}$ and $\hat{\jmath}$.`, [
      r`Where does $\hat{\imath}$ land? That is the first column.`,
    ], { hide: true });
    ex("[0, -1; 1, 0]*[0, -1; 1, 0]", r`A quarter turn done twice is a half turn. Write its matrix from where $\hat{\imath}$ and $\hat{\jmath}$ land, then check that it is $RR$.`, [
      r`A half turn sends $\hat{\imath}$ to $(-1, 0)$.`,
    ], { hide: true });
    ex("[1, 2; 3, 4]*[0, 1; 1, 0]", r`Multiply. The right-hand matrix swaps $\hat{\imath}$ and $\hat{\jmath}$, and it happens first: predict what that does to the columns of the left-hand one.`, [
      r`Column $1$ of the product is $\begin{pmatrix} 1 & 2 \\ 3 & 4 \end{pmatrix}$ times $(0, 1)$: its second column.`,
      r`The answer is a matrix: type it as ‹[p, q; r, s]›.`,
    ]);
    md(r`
> [!summary]
> A matrix is a linear move of the plane, written down as where $\hat{\imath}$ and $\hat{\jmath}$ land, its columns. It sends $(x, y)$ to $x$ times the first column plus $y$ times the second. The product $AB$ is "$B$, then $A$", its columns $A$ times the columns of $B$, and the order matters.
>
> Lesson 2 ran the move forwards. Lesson 3 runs it backwards: given where a vector landed, which vector was it?
`);
  });

  add("03-systems.chalk", "Solving systems by elimination", "Which input lands on a given output: elimination on the augmented matrix, row operations proved to keep the solutions, and the matrices that squash the plane, with no solution or infinitely many.", ({ sec, md, m, ex, sc }) => {
    sec("Solving systems by elimination");
    md(r`
> [!goal]
> Find which input a matrix sends to a given output by elimination on the augmented matrix, and see when there is one answer, none, or infinitely many.
`);
    md(r`Lesson 2 ran a matrix forwards. Now run one backwards: $\begin{pmatrix} 1 & 2 \\ 3 & 4 \end{pmatrix}$ sends some $(x, y)$ to $(5, 6)$. Which?`);
    md(r`The matrix sends $(x, y)$ to $x$ times its first column plus $y$ times its second. So the question is which combination of the columns makes $(5, 6)$; entry by entry, it is two equations, $x + 2y = 5$ and $3x + 4y = 6$.`);
    m("[1, 2; 3, 4]*[x; y]");
    sec("Elimination");
    md(r`By hand you would eliminate: take $3$ times the first equation from the second, so that $x$ drops out of it; solve that for $y$; put it back. Only the numbers matter, so write the system as one table, the **augmented matrix**: one row per equation, the right-hand sides in the last column, ‹[1, 2, 5; 3, 4, 6]›.`);
    md(r`
> [!try]
> Each step below is a move on the equations: swap two, scale one by a nonzero number, or add a multiple of one to another. Before stepping, predict the first move and what the second row becomes.
`);
    m("rref([1, 2, 5; 3, 4, 6])", { step: 0 });
    md(r`The result is in **reduced row echelon form**: each variable stands alone in its own row. The first row says $x = -4$, the second $y = \frac92$. Run it forwards to check:`);
    m("[1, 2; 3, 4]*[-4; 9/2]");
    md(r`Why do the moves never lose the answer, or make up a new one? Draw the equations. The points $(x, y)$ with $x + 2y = 5$ form a line, and so do those with $3x + 4y = 6$; the solution is where the two lines cross.`);
    sc(r`
clock t from 0 to 2
view -7.5, 3.5, -0.8, 6.8
let a2 = 3 - 3*t
let b2 = 4 - 6*t
let c2 = 6 - 15*t
let b1 = 4 - 2*t
let c1 = 14 - 9*t
L1 = line([1, 2], [-1, 3]) thick color 3
L2 = line(c2/(a2^2 + b2^2)*[a2, b2], c2/(a2^2 + b2^2)*[a2, b2] + [-b2, a2]) thick color 4
L2b = line([0, 4.5], [1, 4.5]) thick color 4
L1m = line(c1/(1 + b1^2)*[1, b1], c1/(1 + b1^2)*[1, b1] + [-b1, 1]) thick color 3
X = point([-4, 4.5]) thick color 1
LX = label([-4, 4.5], "(-4, \tfrac92)") color 1
> show L1, L2, X, LX | The two equations as lines: $x + 2y = 5$ (green) and $3x + 4y = 6$ (pink). The solution is where they cross.
> play t to 1 in 3s | Take $3$ times the first row from the second, a little at a time. Part way, the row is $3x + 4y - s\,(x + 2y) = 6 - 5s$, true wherever both equations are: the pink line turns about the crossing, and ends level, $-2y = -9$.
> hide L2; show L2b | Scale the second row by $-\frac12$: $y = \frac92$. The same line, written more simply.
> hide L1; show L1m; play t to 2 in 3s | Take twice the second row from the first. Now the green line turns, about the same point, until it stands upright: $x = -4$.
> | Reduced, each line names one coordinate, and the crossing never moved: $x = -4$, $y = \frac92$.
`);
    md(r`So no move loses the solution: a combination of the equations holds wherever both do, and its line goes through the crossing. Nor does a move make up a new one, because each move can be undone, and undoing it would lose that new solution.`);
    md(r`
> [!theorem] Row operations keep the solutions
> Swapping two rows, scaling a row by a nonzero number and adding a multiple of one row to another do not change the set of solutions. Each move can be undone by another (swap back, scale by the reciprocal, subtract the multiple again), so no solution is gained and none is lost. For rational entries each of the three is proved in Lean, as is elimination as a whole and the claim that its result is in reduced row echelon form: the green dots on the steps.
`);
    md(r`Scaling by $0$ is the one move left out, because it cannot be undone: it turns an equation into $0 = 0$ and forgets it.`);
    sec("Three equations");
    md(r`Three unknowns, three equations, the same moves: $2x + y - z = 8$, $-3x - y + 2z = -11$, $-2x + y + 2z = -3$.`);
    m("rref([2, 1, -1, 8; -3, -1, 2, -11; -2, 1, 2, -3])", { work: true });
    md(r`So $x = 2$, $y = 3$, $z = -1$. Forwards again, all three equations at once:`);
    m("[2, 1, -1; -3, -1, 2; -2, 1, 2]*[2; 3; -1]");
    sec("When it fails");
    md(r`Not every matrix can be run backwards. $\begin{pmatrix} 1 & 2 \\ 2 & 4 \end{pmatrix}$ sends $\hat{\imath}$ to $(1, 2)$ and $\hat{\jmath}$ to $(2, 4)$, in the same direction. Watch the plane:`);
    sc(r`
clock t from 0 to 1
view -3, 6, -2, 8
let M = (1 - t)*[1, 0; 0, 1] + t*[1, 2; 2, 4]
G0 = grid([1, 0; 0, 1]) faint color 6
G = grid(M) color 2
Q = poly(0, M*[1; 0], M*[1; 1], M*[0; 1]) color 5
K = line(0, [1, 2]) dashed color 6
I = arrow(0, M*[1; 0]) thick color 3
J = arrow(0, M*[0; 1]) thick color 4
P1 = point(M*[3; 0]) color 1
P2 = point(M*[1; 1]) color 1
P3 = point(M*[-1; 2]) color 1
T = point([3, 7]) thick color 6
LT = label([3, 7], "(3, 7)") color 6
> wait 1s | The grid, the unit square on $\hat{\imath}$ (green) and $\hat{\jmath}$ (pink), and three points: $(3, 0)$, $(1, 1)$ and $(-1, 2)$.
> show K; play t to 1 in 4s | Apply the matrix: $\hat{\imath}$ goes to $(1, 2)$, $\hat{\jmath}$ to $(2, 4)$, and the whole plane is squashed onto the line $y = 2x$, the square to a segment of it. All three points land on $(3, 6)$.
> show T, LT | Nothing lands on $(3, 7)$, off the line.
`);
    md(r`Every output lies on one line. A target on it, such as $(3, 6)$, is hit by a whole line of inputs; a target off it, such as $(3, 7)$, by none. Elimination finds both:`);
    m("rref([1, 2, 3; 2, 4, 6])", { work: true });
    md(r`A row of zeros: the second equation was twice the first, and only $x + 2y = 3$ is left, a whole line of solutions.`);
    m("rref([1, 2, 3; 2, 4, 7])", { work: true });
    md(r`The last row says $0x + 0y = 1$: no solution.`);
    ex("rref([1, 1, 3; 1, -1, 1])", r`Solve $x + y = 3,\ x - y = 1$ by reducing the augmented matrix. Give the reduced matrix.`, [
      r`The augmented matrix is ‹[1, 1, 3; 1, -1, 1]›.`,
      r`Subtract the first row from the second, giving $0, -2, -2$; scale that by $-\frac12$; then subtract it from the first row.`,
    ], { hide: true });
    ex("rref([2, 4, 6; 1, 3, 4])", r`Reduce the augmented matrix of $2x + 4y = 6,\ x + 3y = 4$.`, [
      r`Scale the first row by $\frac12$ first.`,
    ], { hide: true });
    ex("rref([3, 1, 5; 1, 2, 5])", r`Lesson 1 asked for $a$ and $b$ with $a\,(3, 1) + b\,(1, 2) = (5, 5)$, found by dragging. Find them by elimination: give the reduced augmented matrix.`, [
      r`The columns are $(3, 1)$, $(1, 2)$ and the target $(5, 5)$: ‹[3, 1, 5; 1, 2, 5]›.`,
    ], { hide: true });
    ex("rref([1, -1, 2; -2, 2, 1])", r`Reduce the augmented matrix of $x - y = 2,\ -2x + 2y = 1$. How many solutions are there?`, [
      r`Add twice the first row to the second.`,
      r`A row $0, 0, c$ with $c \neq 0$ says $0 = c$.`,
    ], { hide: true });
    md(r`
> [!note] Application: balancing chemical equations
> A system whose right-hand sides are all $0$ has $x = 0$ as a solution, and the question is which others it has. [Balancing chemical equations](#course=linear-algebra&lesson=3&app=1), an optional notebook beside this lesson, finds the coefficients of a reaction that way: one equation per element, solved by elimination.
`);
    md(r`
> [!summary]
> Solving $A\,x = b$ asks which input $A$ sends to $b$. Elimination answers it with three moves on the augmented matrix, each of which can be undone and so keeps the solutions, until each variable stands alone. A matrix that squashes the plane onto a line cannot be run backwards: a target on the line has infinitely many inputs, one off it has none.
>
> How can you tell from the matrix alone, before solving anything, whether it squashes the plane? Lesson 4 measures what it does to area.
`);
  });

  app("03a-balancing.chalk", "Balancing chemical equations", "Atoms are neither made nor destroyed: one equation per element, the coefficients of a reaction as the null space of a matrix, found by elimination, and reactions with two balancings or none.", ({ sec, md, m, ex }) => {
    sec("Balancing chemical equations");
    md(r`
> [!goal]
> Turn a chemical reaction into a system of equations, one per element; find its coefficients by elimination as the null space of a matrix; and read off what it means when there are two independent balancings, or none.
`);
    md(r`An application of lesson 3, outside the course's order: nothing later depends on it. No chemistry is assumed beyond what a formula says: $\mathrm{H_2O}$ is a molecule of two hydrogen atoms and one oxygen atom.`);
    md(r`Methane burns in oxygen to give carbon dioxide and water:
$$\mathrm{CH_4} + \mathrm{O_2} \to \mathrm{CO_2} + \mathrm{H_2O}.$$
As written it is not right. The left has four hydrogen atoms and the right two, and atoms are neither made nor destroyed in a reaction. **Balancing** it means finding how many molecules of each take part, whole numbers $a, b, c, d$ with
$$a\,\mathrm{CH_4} + b\,\mathrm{O_2} \to c\,\mathrm{CO_2} + d\,\mathrm{H_2O}$$
and as many atoms of each element on the left as on the right.`);
    sec("One equation per element");
    md(r`Count each element on both sides:

- **carbon:** $a$ on the left (one in each $\mathrm{CH_4}$), $c$ on the right: $a = c$;
- **hydrogen:** $4a$ on the left, $2d$ on the right: $4a = 2d$;
- **oxygen:** $2b$ on the left, $2c + d$ on the right: $2b = 2c + d$.

Move everything to the left: $a - c = 0$, $4a - 2d = 0$, $2b - 2c - d = 0$. Three equations in four unknowns, and every right-hand side is $0$.`);
    md(r`
> [!definition] The element matrix
> One row per element, one column per compound, each entry the number of atoms of that element in one molecule of that compound, with a minus sign for the products. The coefficients are a vector $x$ with $M x = 0$. A system with every right-hand side $0$ is **homogeneous**, and its solutions are the **null space** of $M$.
`);
    md(r`The columns here are $\mathrm{CH_4}$, $\mathrm{O_2}$, $\mathrm{CO_2}$, $\mathrm{H_2O}$, and the rows carbon, hydrogen, oxygen:`);
    m("let M = [1, 0, -1, 0; 4, 0, 0, -2; 0, 2, -2, -1]");
    md(r`
> [!try]
> Three equations and four unknowns. How many unknowns will be left free after elimination, if no equation is a combination of the others? And can $a = b = c = d = 0$ be the answer the chemist wants?
`);
    md(r`$x = 0$ always solves a homogeneous system (no molecules, no atoms), and is no use. Eliminate to see what else does. No augmented column is needed: it would be all zeros, and the row moves keep it so.`);
    m("rref(M)", { work: true });
    md(r`Columns 1 to 3 have pivots and column 4 does not, so $d$ is free. Each row gives a pivot variable from it: $a - \tfrac12 d = 0$, $b - d = 0$, $c - \tfrac12 d = 0$. So $a = \tfrac12 d$, $b = d$, $c = \tfrac12 d$, for any $d$. Every balancing is a multiple of one: twice as much methane burns with twice as much oxygen.`);
    md(r`
> [!definition] A basis of the null space
> ‹nullspace(M)› does this reading for you. Each free variable in turn is set to $1$ and the others to $0$, and the pivot rows give the rest. The vectors it finds are the columns of its answer; every solution is a combination of them. The engine checks each one against every equation of $M$ before showing it.
`);
    m("nullspace(M)", { work: true });
    md(r`Molecules come whole. Multiply by $2$, the smallest number that clears the fractions:`);
    m("2*nullspace(M)");
    md(r`So $\mathrm{CH_4} + 2\,\mathrm{O_2} \to \mathrm{CO_2} + 2\,\mathrm{H_2O}$ (a coefficient of $1$ is not written). Check it the way lesson 2 runs a matrix forwards: every element's count comes out $0$, as many atoms on the right as on the left.`);
    m("M*[1; 2; 1; 2]");
    sec("A harder one");
    md(r`Potassium permanganate and hydrochloric acid give potassium chloride, manganese chloride, water and chlorine:
$$\mathrm{KMnO_4} + \mathrm{HCl} \to \mathrm{KCl} + \mathrm{MnCl_2} + \mathrm{H_2O} + \mathrm{Cl_2}.$$
Guessing is slow here. The method is the same: rows for potassium, manganese, oxygen, hydrogen and chlorine, columns for the six compounds in order.`);
    m("nullspace([1, 0, -1, 0, 0, 0; 1, 0, 0, -1, 0, 0; 4, 0, 0, 0, -1, 0; 0, 1, 0, 0, -2, 0; 0, 1, -1, -2, 0, -2])", { work: true });
    md(r`One free variable, so one balancing up to a multiple. The denominators are fifths: multiply by $5$.`);
    m("5*nullspace([1, 0, -1, 0, 0, 0; 1, 0, 0, -1, 0, 0; 4, 0, 0, 0, -1, 0; 0, 1, 0, 0, -2, 0; 0, 1, -1, -2, 0, -2])");
    md(r`$2\,\mathrm{KMnO_4} + 16\,\mathrm{HCl} \to 2\,\mathrm{KCl} + 2\,\mathrm{MnCl_2} + 8\,\mathrm{H_2O} + 5\,\mathrm{Cl_2}$.`);
    sec("Two balancings at once");
    md(r`Carbon burning in too little oxygen gives a mixture of carbon monoxide and carbon dioxide: $\mathrm{C} + \mathrm{O_2} \to \mathrm{CO} + \mathrm{CO_2}$. Two elements, four compounds:`);
    m("nullspace([1, 0, -1, -1; 0, 2, -1, -2])", { work: true });
    md(r`Two free variables, so the null space has two dimensions, and the answer has two columns. The first, doubled to whole numbers, is $2\,\mathrm{C} + \mathrm{O_2} \to 2\,\mathrm{CO}$, with no $\mathrm{CO_2}$; the second is $\mathrm{C} + \mathrm{O_2} \to \mathrm{CO_2}$, with no $\mathrm{CO}$. Every balancing of the equation is a combination of the two: it describes two reactions happening side by side, and counting atoms cannot say how much of each. That depends on how much oxygen there is, which is chemistry, not algebra.`);
    md(r`
> [!mistake]
> A negative coefficient in a combination means that compound is on the other side of the reaction: a combination of the two columns with a negative amount of $\mathrm{CO}$ makes it a reactant instead. A balancing of the reaction as written needs every coefficient positive.
`);
    sec("One that cannot be balanced");
    md(r`Can carbon monoxide turn into carbon dioxide on its own, $\mathrm{CO} \to \mathrm{CO_2}$?`);
    m("nullspace([1, -1; 1, -2])", { work: true });
    md(r`Both columns have pivots, so nothing is free and the only solution is $0$: no balancing. The extra oxygen atom has to come from somewhere. With oxygen as a reactant, $\mathrm{CO} + \mathrm{O_2} \to \mathrm{CO_2}$, there is one:`);
    m("nullspace([1, 0, -1; 1, 2, -2])");
    md(r`$2\,\mathrm{CO} + \mathrm{O_2} \to 2\,\mathrm{CO_2}$.`);
    sec("Exercises");
    md(r`Build each matrix yourself: one row per element, one column per compound in the order written, products negative. Give the coefficients as a column, ‹[1; 2; 1; 2]›, in the smallest whole numbers (any multiple of the right one is counted right). ↻ Another one gives another reaction.`);
    ex("nullspace([3, 0, -1, 0; 8, 0, 0, -2; 0, 2, -2, -1])", r`Balance the burning of propane, $\mathrm{C_3H_8} + \mathrm{O_2} \to \mathrm{CO_2} + \mathrm{H_2O}$.`, [
      r`The rows are carbon, hydrogen and oxygen; the $\mathrm{C_3H_8}$ column is $3, 8, 0$.`,
      r`The null space is the multiples of $(\tfrac14, \tfrac54, \tfrac34, 1)$.`,
    ], { hide: true });
    ex("nullspace([1, 0, -2; 0, 2, -3])", r`Iron rusts: balance $\mathrm{Fe} + \mathrm{O_2} \to \mathrm{Fe_2O_3}$.`, [
      r`Two elements, iron and oxygen, and three compounds: ‹[1, 0, -2; 0, 2, -3]›.`,
      r`Set the $\mathrm{Fe_2O_3}$ coefficient to $1$ and clear the fractions.`,
    ], { hide: true });
    ex("nullspace([1, 0, -1, 0; 2, 0, 0, -1; 2, 1, 0, -2; 0, 1, -2, 0])", r`Balance $\mathrm{Ca(OH)_2} + \mathrm{HCl} \to \mathrm{CaCl_2} + \mathrm{H_2O}$. The $2$ after the parentheses doubles what is inside: one $\mathrm{Ca(OH)_2}$ has two oxygen atoms and two hydrogen atoms.`, [
      r`The rows are calcium, oxygen, hydrogen and chlorine; the $\mathrm{Ca(OH)_2}$ column is $1, 2, 2, 0$.`,
    ], { hide: true });
    ex("nullspace([2, 0, -2, -2; 0, 2, -1, -2])", r`Hydrogen and oxygen can give water or hydrogen peroxide: $\mathrm{H_2} + \mathrm{O_2} \to \mathrm{H_2O} + \mathrm{H_2O_2}$. Give a basis of the balancings: two independent ones, as the two columns of a matrix ‹[a, e; b, f; c, g; d, h]›.`, [
      r`Two elements and four compounds: two free variables.`,
      r`One balancing makes only water, the other only hydrogen peroxide.`,
    ], { hide: true });
    md(r`
> [!summary]
> A reaction balances when every element has as many atoms on each side: one homogeneous equation per element, in the coefficients. Its solutions are the null space of the element matrix, found by elimination: each free variable gives one basis vector, scaled to whole numbers. One free variable is one reaction; two are two reactions mixed, in proportions the atoms do not decide; none means the equation is missing a compound.
`);
  });

  add("04-determinants.chalk", "Determinants: how a matrix scales area", "The determinant as the factor by which a matrix scales area, ad − bc from a picture, its sign as a flip, zero as squashing with no inverse, and why determinants multiply.", ({ sec, md, m, ex, sc }) => {
    sec("Determinants: how a matrix scales area");
    md(r`
> [!goal]
> Find the factor by which a matrix scales area, get $ad - bc$ from a picture, and read a flip and the lack of an inverse off its sign and its zeros.
`);
    md(r`Lesson 3's $\begin{pmatrix} 1 & 2 \\ 2 & 4 \end{pmatrix}$ squashed the plane onto a line, and could not be run backwards. How could you tell that from the four entries alone? Watch what a matrix does to area.`);
    sc(r`
clock t from 0 to 1
view -1.5, 5.8, -1.2, 5.4
let M = (1 - t)*[1, 0; 0, 1] + t*[3, 1; 1, 2]
G0 = grid([1, 0; 0, 1]) faint color 6
G = grid(M) color 2
Q = poly(0, M*[1; 0], M*[1; 1], M*[0; 1]) color 1
N = poly(M*[0; 1], M*[1; 1], M*[1; 2], M*[0; 2]) color 5
I = arrow(0, M*[1; 0]) thick color 3
J = arrow(0, M*[0; 1]) thick color 4
A = value(det(M), "\text{area} = ")
T1 = poly(0, [3, 0], [3, 1]) faint color 3
T2 = poly([4, 3], [1, 3], [1, 2]) faint color 3
T3 = poly([3, 1], [4, 1], [4, 3]) faint color 4
T4 = poly([1, 2], [0, 2], 0) faint color 4
S1 = poly([3, 0], [4, 0], [4, 1], [3, 1]) faint color 6
S2 = poly([0, 2], [1, 2], [1, 3], [0, 3]) faint color 6
> show N; wait 1s | The grid, and the unit square on $\hat{\imath}$ (green) and $\hat{\jmath}$ (pink): area $1$, like the square above it.
> show A; play t to 1 in 4s | Apply $\begin{pmatrix} 3 & 1 \\ 1 & 2 \end{pmatrix}$: $\hat{\imath}$ lands on $(3, 1)$, $\hat{\jmath}$ on $(1, 2)$, and the square on the parallelogram they span. The square above it, and every other grid square, becomes a copy of it.
> hide N; show T1, T2, T3, T4, S1, S2 | Why $5$: box it in. The box is $3 + 1$ by $1 + 2$. Outside the parallelogram are two triangles of area $\frac32$ (green), two of area $1$ (pink) and two unit squares: $12 - 3 - 2 - 2 = 5$.
`);
    md(r`Because the grid lines stay parallel and evenly spaced, every grid square becomes the same parallelogram, so every area (fill a shape with small squares) is scaled by one factor: the area of the parallelogram the columns span. That factor is the **determinant**. For columns $(a, c)$ and $(b, d)$ with positive entries, as in the picture, the box is $a + b$ by $c + d$, and what lies outside is two triangles of area $\frac12 ac$, two of area $\frac12 bd$, and two rectangles $b$ by $c$:`);
    m("expand((a + b)*(c + d) - a*c - b*d - 2*b*c)");
    md(r`
> [!definition] Determinant of a $2 \times 2$ matrix
> $\det \begin{pmatrix} a & b \\ c & d \end{pmatrix} = ad - bc$: the factor by which the matrix scales area, with a sign that is the next section's subject.
`);
    m("det([a, b; c, d])");
    m("let A = [3, 1; 1, 2]");
    m("det(A)", { step: 0 });
    md(r`
> [!try]
> Predict before computing. Stretching by $a$ across and by $d$ upwards should scale area by $ad$. A shear slides each square into a parallelogram with the same base and height, so it should not change area at all.
`);
    m("det([a, 0; 0, d])");
    m("det([1, k; 0, 1])");
    sec("The sign: flipping the plane over");
    md(r`$ad - bc$ can be negative, and an area cannot. Swap the columns of $\begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$: $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ sends $\hat{\imath}$ to $(0, 1)$ and $\hat{\jmath}$ to $(1, 0)$, a mirror in the line $y = x$.`);
    m("det([0, 1; 1, 0])");
    sc(r`
clock t from 0 to 1
view -0.8, 1.8, -0.5, 1.5
let M = [1 - t, t; t, 1 - t]
G0 = grid([1, 0; 0, 1]) faint color 6
G = grid(M) color 2
Q = poly(0, M*[1; 0], M*[1; 1], M*[0; 1]) color 1
I = arrow(0, M*[1; 0]) thick color 3
LI = label(M*[1; 0], "\hat{\imath}") color 3
J = arrow(0, M*[0; 1]) thick color 4
LJ = label(M*[0; 1], "\hat{\jmath}") color 4
D = value(det(M), "\det = ")
> wait 1s | The unit square: $\hat{\jmath}$ is a quarter turn counterclockwise from $\hat{\imath}$.
> play t to 0.5 in 2.5s | Slide $\hat{\imath}$ toward $(0, 1)$ and $\hat{\jmath}$ toward $(1, 0)$. Halfway they meet, the square is flat, and the determinant is $0$.
> play t to 1 in 2.5s | They pass each other, and the square opens out again, the same size but mirrored: now $\hat{\jmath}$ is clockwise from $\hat{\imath}$, and the determinant is $-1$.
`);
    md(r`The size of the area is unchanged; the negative sign records that the plane has been turned over. Halfway the matrix is $\begin{pmatrix} \frac12 & \frac12 \\ \frac12 & \frac12 \end{pmatrix}$, both columns on the line $y = x$. Along the way the determinant the scene read off is a straight run from $1$ to $-1$:`);
    m("expand(det([1 - t, t; t, 1 - t]))");
    md(r`That is no accident of this path: the determinant changes continuously as the entries do, so any continuous way of turning the plane into its mirror image passes through a moment with no area.`);
    sec("Zero: squashed flat");
    md(r`Back to the opening question. A determinant of $0$ means the unit square goes to something with no area: the columns lie on one line, and the plane is squashed onto it (or onto $0$), as in lesson 3's picture.`);
    m("det([1, 2; 2, 4])");
    md(r`Squashing cannot be undone: many inputs land on each output, as lesson 3 found. When the determinant is not $0$ nothing is squashed, every target has exactly one input, and the move can be undone. Undoing $A$ means finding the inputs that $A$ sends to $\hat{\imath}$ and to $\hat{\jmath}$: those are the columns of the **inverse**. Elimination finds both at once, with both targets in the augmented matrix:`);
    m("rref([3, 1, 1, 0; 1, 2, 0, 1])");
    md(r`The right half is the inverse; $A$ times it gives back $\hat{\imath}$ and $\hat{\jmath}$. Every entry has $5 = \det A$ underneath: dividing by the determinant is part of undoing a matrix, and a determinant of $0$ cannot be divided by.`);
    m("A*[2/5, -1/5; -1/5, 3/5]");
    md(r`
> [!theorem] Invertibility
> A square matrix has an inverse exactly when its determinant is not zero.
`);
    sec("One move after another");
    md(r`Do $B$, then $A$. $B$ scales every area by $\det B$, then $A$ scales the result by $\det A$, so together they scale it by the product:`);
    md(r`
> [!theorem] Determinant of a product
> $\det(AB) = \det A \cdot \det B$.
`);
    m("let B = [1, -1; 1, 1]");
    m("det(B)");
    m("det(A*B)");
    md(r`
> [!mistake]
> Area scales multiply; they do not add. The tempting $\det(A + B) = \det A + \det B$ is false: here it would be $5 + 2 = 7$.
`);
    m("det(A + B)");
    sec("Three dimensions");
    md(r`A $3 \times 3$ matrix moves space, sending the three unit arrows to its three columns, and its determinant is the factor by which it scales volume: the signed volume of the slanted box the columns span. ‹det› expands it along the first row. A determinant of $0$ means space is squashed onto a plane, a line or a point.`);
    m("det([2, 1, 0; 1, 3, 1; 0, 1, 2])");
    ex("det([2, 1; 5, 3])", r`By what factor does $\begin{pmatrix} 2 & 1 \\ 5 & 3 \end{pmatrix}$ scale area?`, [r`$ad - bc$ with $a = 2,\ b = 1,\ c = 5,\ d = 3$.`]);
    ex("det([3, 6; 1, 2])", r`Compute the determinant. Is the matrix invertible?`, [r`Is one column a multiple of the other?`]);
    ex("det(2*[1, 2; 3, 4])", r`Invent it: $\det \begin{pmatrix} 1 & 2 \\ 3 & 4 \end{pmatrix} = -2$. Predict the determinant of twice that matrix, $\begin{pmatrix} 2 & 4 \\ 6 & 8 \end{pmatrix}$, before computing it.`, [
      r`Doubling every entry doubles both columns: both sides of the parallelogram.`,
      r`Not $2 \cdot (-2)$.`,
    ], { hide: true });
    ex("det([1, 0, 0; 0, 2, 0; 0, 0, 3])", r`By what factor does $\begin{pmatrix} 1 & 0 & 0 \\ 0 & 2 & 0 \\ 0 & 0 & 3 \end{pmatrix}$ scale volume?`, [r`It stretches the unit cube into a box, $1$ by $2$ by $3$.`]);
    md(r`
> [!summary]
> The determinant is the factor by which a matrix scales area (volume, in space): the area of the parallelogram its columns span, $ad - bc$ for a $2 \times 2$ matrix. A negative sign means the plane is flipped over; $0$ means it is squashed flat, which is exactly when there is no inverse. One move after another multiplies the factors.
>
> A diagonal matrix such as $\begin{pmatrix} 3 & 0 \\ 0 & 1 \end{pmatrix}$ is the easiest kind to understand: it stretches along the axes, by $3$ and by $1$, and its determinant is $3 \cdot 1$. Most matrices are not diagonal. But perhaps that is only because $\hat{\imath}$ and $\hat{\jmath}$ are the wrong arrows to describe them with: are there directions a matrix only stretches? Lesson 5.
`);
  });

  add("05-change-of-basis.chalk", "Change of basis and eigenvectors", "Describing the plane with arrows of your own choosing, the matrix that translates between descriptions, and the arrows a matrix only stretches, in which it is a diagonal matrix.", ({ sec, md, m, ex, sc }) => {
    sec("Change of basis and eigenvectors");
    md(r`
> [!goal]
> Describe vectors with two arrows of your own choosing, translate between that description and ours, and find the arrows a matrix only stretches.
`);
    md(r`Lesson 4 ended on a hope. $A = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ sends $\hat{\imath}$ to $(2, 1)$ and $\hat{\jmath}$ to $(1, 2)$: it turns both and stretches both, and its columns say little more. Seen through other arrows, might it be as simple as a diagonal matrix? That is two questions. How do you describe the plane with arrows other than $\hat{\imath}$ and $\hat{\jmath}$? And which arrows suit $A$?`);
    sec("Coordinates in another basis");
    md(r`Lesson 1 found that two arrows not on one line reach every point: their stretched copies lay a slanted grid over the plane. So any such pair can stand in for $\hat{\imath}$ and $\hat{\jmath}$. Take $b_1 = (2, 1)$ and $b_2 = (-1, 1)$, and walk two steps along $b_1$ and one along $b_2$. Where do you end up, in our terms?`);
    sc(r`
clock t from 0 to 1
view -3.6, 5.6, -1.2, 4.2
let P = [2, -1; 1, 1]
let M = (1 - t)*[1, 0; 0, 1] + t*P
G0 = grid([1, 0; 0, 1]) faint color 6
G = grid(M) color 2
B1 = arrow(0, M*[1; 0]) thick color 3
LB1 = label(M*[1; 0], "b_1") color 3
B2 = arrow(0, M*[0; 1]) thick color 4
LB2 = label(M*[0; 1], "b_2") color 4
V = point(M*[2; 1]) thick color 1
LV = label(M*[2; 1], "v") color 1
W1 = arrow(0, 2*P*[1; 0]) color 3
W2 = arrow(2*P*[1; 0], P*[2; 1]) color 4
> show G0, B1, LB1, B2, LB2, V, LV | Our grid, and the point $(2, 1)$ on it: two steps along $\hat{\imath}$ and one along $\hat{\jmath}$. The two arrows are about to become $b_1$ and $b_2$.
> show G; play t to 1 in 4s | Carry the grid along with $P = \begin{pmatrix} 2 & -1 \\ 1 & 1 \end{pmatrix}$, whose columns are $b_1$ and $b_2$. The arrows land on $b_1$ and $b_2$, the grid becomes theirs, and the point keeps its place on it: it lands at $v = 2b_1 + b_2 = (3, 3)$.
> show W1, W2 | Two steps along $b_1$ and one along $b_2$: described with $b_1$ and $b_2$, $v$ is $(2, 1)$; described with $\hat{\imath}$ and $\hat{\jmath}$, it is $(3, 3)$.
`);
    md(r`Each vector has exactly one such description. Two different pairs for one vector would subtract to a combination of $b_1$ and $b_2$ that is $0$ without both numbers being $0$, and then $b_1$ and $b_2$ would lie on one line.`);
    md(r`
> [!definition] Basis and coordinates
> Two vectors $b_1, b_2$ of the plane that do not lie on one line are a **basis**: every vector is $v = c_1 b_1 + c_2 b_2$ for exactly one pair $(c_1, c_2)$, its **coordinates** in that basis. $\hat{\imath}$ and $\hat{\jmath}$ are one basis among many.
`);
    md(r`Their coordinates into ours is what the scene did, with $P$, the matrix whose columns are $b_1$ and $b_2$. Lesson 2 says why: $P$ sends $(c_1, c_2)$ to $c_1$ times its first column plus $c_2$ times its second, which is $c_1 b_1 + c_2 b_2$.`);
    m("let P = [2, -1; 1, 1]");
    m("P*[2; 1]");
    md(r`Ours into theirs is the same question run backwards, which is lesson 3's: which input does $P$ send to $v$?`);
    md(r`
> [!try]
> Before the next cell: which augmented matrix gives the coordinates of $(3, 3)$, and what should its last column come out as?
`);
    m("rref([2, -1, 3; 1, 1, 3])", { work: true });
    md(r`The last column is the coordinates, $(2, 1)$: elimination undid $P$.`);
    md(r`
> [!theorem] Finding coordinates is solving a system
> The coordinates $c$ of $v$ in the basis are the solution of $Pc = v$: elimination on $P$ with $v$ beside it. Since $b_1$ and $b_2$ are not on one line, $\det P \neq 0$ (lesson 4), and there is exactly one solution.
`);
    sec("Arrows a matrix only stretches");
    md(r`Now the second question: which arrows suit $A$? The best would be arrows that $A$ does not turn at all, only stretches. Along such an arrow, $A$ acts like a plain number.`);
    md(r`
> [!try]
> $A$ sends $(1, 0)$ to its first column, $(2, 1)$: off the line through $(1, 0)$. Before the scene, work out where it sends $(1, 1)$. Is that on the line through $(1, 1)$?
`);
    sc(r`
clock t from 0 to 1
view -3.6, 4.6, -1.4, 3.9
let A = [2, 1; 1, 2]
let M = (1 - t)*[1, 0; 0, 1] + t*A
G0 = grid([1, 0; 0, 1]) faint color 6
G = grid(M) color 2
K1 = line(0, [1, 1]) dashed color 3
K2 = line(0, [1, -1]) dashed color 4
U = arrow(0, M*[1; 1]) thick color 3
LU = label(M*[1; 1], "u") color 3
W = arrow(0, M*[-0.5; 0.5]) thick color 4
LW = label(M*[-0.5; 0.5], "w") color 4
X = arrow(0, M*[1; 0]) thick color 1
KX = line(0, [1, 0]) dashed color 1
> show G0, U, LU, W, LW, X, KX | Three vectors, each on a line through $0$: $u = (1, 1)$, $w = (-\frac12, \frac12)$, and $(1, 0)$ in orange.
> show G; play t to 1 in 4s | Apply $A$. The orange vector $(1, 0)$ is turned off its line, to $(2, 1)$.
> show K1, K2 | But $u$ stays on its line, stretched three times to $(3, 3)$, and $w$ stays exactly where it was: stretched by $1$.
`);
    md(r`Arrows like $u$ and $w$ are what we were looking for, and they have a name.`);
    md(r`
> [!definition] Eigenvector and eigenvalue
> A nonzero vector $v$ is an **eigenvector** of $A$ when $A$ only stretches it: $Av = \lambda v$ for a number $\lambda$, its **eigenvalue**. The line through $v$ is then carried onto itself. In the scene, $u$ has eigenvalue $3$ and $w$ has eigenvalue $1$.
`);
    m("let A = [2, 1; 1, 2]");
    m("A*[1; 1]");
    m("A*[-1; 1]");
    md(r`$u$ and $w$ were found by looking at a picture. How would you find them for a matrix you cannot picture?`);
    md(r`
> [!try]
> Invent it. $Av = \lambda v$ says $(A - \lambda I)v = 0$, where $I = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$: the matrix $A - \lambda I$ sends a nonzero vector to $0$. What does lesson 4 say about such a matrix, and what equation does that give for $\lambda$?
`);
    md(r`
> [!theorem] The characteristic polynomial
> If $A - \lambda I$ sends a nonzero $v$ to $0$, where it also sends $0$, it squashes the plane and cannot be undone, so $\det(A - \lambda I) = 0$. That is an equation in $\lambda$ alone: the eigenvalues are the roots of the polynomial $\det(A - \lambda I)$.
`);
    md(r`For $A$, writing $x$ for $\lambda$: $(2 - x)^2 - 1 = x^2 - 4x + 3 = (x - 1)(x - 3)$, with roots $1$ and $3$, the two stretches in the scene.`);
    m("expand(det(A - x*[1, 0; 0, 1]))");
    m("subst(det(A - x*[1, 0; 0, 1]), x, 3)");
    m("subst(det(A - x*[1, 0; 0, 1]), x, 1)");
    md(r`Each eigenvalue then gives its eigenvectors: the inputs that $A - \lambda I$ sends to $0$, found by elimination again. For $\lambda = 3$, $A - 3I = \begin{pmatrix} -1 & 1 \\ 1 & -1 \end{pmatrix}$, with $0$ as the target:`);
    m("rref([-1, 1, 0; 1, -1, 0])", { work: true });
    md(r`A row of zeros, and $x - y = 0$: a whole line of solutions, the line through $u = (1, 1)$.`);
    sec("The matrix in its own basis");
    md(r`Back to the opening question. Describe the plane with the eigenvectors, $b_1 = (1, 1)$ and $b_2 = (-1, 1)$, and ask, as lesson 2 did, where $A$ sends the two arrows. Multiplying by the matrix whose columns they are does both at once:`);
    m("A*[1, -1; 1, 1]");
    md(r`
> [!try]
> The columns are $3b_1$ and $b_2$. Written in the new basis, what are their coordinates? So what matrix is $A$, described with $b_1$ and $b_2$?
`);
    md(r`
> [!intuition] In its own basis a matrix is simple
> In the basis of its eigenvectors, $A$ sends $b_1$ to $3b_1$, coordinates $(3, 0)$, and $b_2$ to itself, $(0, 1)$: described with them, $A$ is the diagonal matrix $\begin{pmatrix} 3 & 0 \\ 0 & 1 \end{pmatrix}$, a stretch by $3$ along $u$'s line and none along $w$'s. That is what the scene showed and what the columns $(2, 1)$ and $(1, 2)$ hid; even $\det A = 3$ is the product of the two stretches. Choosing the basis well is most of understanding a matrix.
`);
    ex("rref([1, 1, 3; 1, -1, 1])", r`Find the coordinates of $v = (3, 1)$ in the basis $b_1 = (1, 1)$, $b_2 = (1, -1)$: reduce the augmented matrix, and give the reduced matrix.`, [
      r`The augmented matrix has $b_1$ and $b_2$ as columns, then $v$: ‹[1, 1, 3; 1, -1, 1]›.`,
      r`The coordinates are the last column of the reduced matrix.`,
    ]);
    ex("[2, 1; 1, 2]*[1; -1]", r`Apply $A = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ to $(1, -1)$, as a column. Then compare: is $(1, -1)$ an eigenvector, and with which eigenvalue?`, [r`Compare the answer with $(1, -1)$ itself.`]);
    ex("[3, 0; 0, 1]*[2; 5]", r`Described with its eigenvectors, $A$ is $\begin{pmatrix} 3 & 0 \\ 0 & 1 \end{pmatrix}$. The vector with coordinates $(2, 5)$ in that basis: what are the coordinates of where $A$ sends it? Answer as a column.`, [r`A diagonal matrix scales each coordinate by its own entry.`], { hide: true });
    ex("expand(det([0, -1; 1, 0] - x*[1, 0; 0, 1]))", r`Invent it: the quarter turn $R = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ of lesson 2 turns every arrow, so it should have no eigenvectors. Give $\det(R - xI)$, expanded, and see why it has no real roots.`, [
      r`$R - xI = \begin{pmatrix} -x & -1 \\ 1 & -x \end{pmatrix}$.`,
      r`Its determinant is $(-x)(-x) - (-1) \cdot 1$.`,
    ], { hide: true });
    md(r`
> [!summary]
> Any two arrows not on one line are a basis, and give every vector coordinates. The matrix $P$ whose columns they are turns those coordinates into ours, and elimination turns ours into them. An eigenvector is an arrow a matrix only stretches, by its eigenvalue, a root of $\det(A - \lambda I)$. Described with a basis of eigenvectors, the matrix is diagonal: a stretch along each. Not every matrix has one: a quarter turn turns every arrow.
`);
  });
});

// ---------------------------------------------------------------------------------------------------
// λ-calculus I and II. The Lean of each course is one development, grown lesson by lesson (a Lean
// prelude): an interpreter for the untyped calculus, then a typed calculus, a typed language and its
// safety proof. After "A Programmer's Guide to Lambda Calculus", whose Lean the first course follows.
course("lambda", "λ-calculus I: computing with functions",
  "What if functions were the only thing? Terms, free and bound variables, substitution without capture, β-reduction and normal forms, evaluation strategies, de Bruijn indices, Church encodings and recursion by fixed points; an interpreter built in Lean alongside.",
  "Logic and computation", (add, app) => {

  add("01-terms.chalk", "Terms and notation", "A language with nothing but functions: variables, functions and applications, how they are written, and a first β-step.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Terms and notation");
    md(r`
> [!goal]
> Read and write λ-terms, and take a first step of computation with them.
`);
    md(r`What if functions were the only thing? No numbers, no booleans, no loops, no data: only functions, which take a function and give back a function. It sounds too little to compute anything with. This course shows it is enough: by lesson 7 these functions count, add and choose, and by lesson 8 they loop. First, what would such programs look like?`);
    sec("Functions without names");
    md(r`Start from a function you know, $f(x) = x + 1$. The name $f$ is not needed to say what it does: write $x \mapsto x + 1$, or in Church's notation $\lambda x.\, x + 1$. Now take away $+$ and $1$, since there are only functions. Three things are left to write:`);
    md(r`
> [!definition] λ-terms
> A **term** is one of three things: a **variable** $x$; a **function** (an abstraction) $\lambda x.\, M$, which takes $x$ and gives $M$; or an **application** $M\ N$, the function $M$ applied to the argument $N$, written side by side with no brackets round the argument. Nothing else: everything else will be built from these three.
`);
    md(r`Type λ as ‹\lam› then space, or a backslash: ‹\x. x› is $\lambda x.\, x$.`);
    sec("Two arguments, and the parentheses");
    md(r`
> [!try]
> Every function here takes one argument. How would you write a function of two, such as $(x, y) \mapsto x$?
`);
    md(r`Take $x$ and give back a function that takes $y$: $\lambda x.\, \lambda y.\, x$. Giving it $a$ and then $b$ is $((\lambda x.\, \lambda y.\, x)\ a)\ b$. Functions returning functions are everywhere, so three conventions keep the parentheses down:

- application groups to the left: $f\ a\ b$ is $(f\ a)\ b$, the arguments taken one at a time;
- a λ's body reaches as far right as it can: $\lambda x.\, f\ x$ is $\lambda x.\, (f\ x)$, not $(\lambda x.\, f)\ x$;
- $\lambda x\ y.\, M$ is short for $\lambda x.\, \lambda y.\, M$.

A cell with only a term prints it back with as few parentheses as these rules allow (the reading beside the first is a preview of lesson 7):`);
    m("(λx. (λy. (x y)))");
    m("λx y z. x z (y z)");
    sec("A first β-step");
    md(r`With nothing but functions, the only thing that can happen is a function meeting its argument. What should $(\lambda x.\, M)\ N$ become? What $f(3)$ becomes for $f(x) = x + 1$: the body, with the argument put in for the parameter.`);
    md(r`
> [!definition] β-reduction
> A **redex** is a function applied to an argument, $(\lambda x.\, M)\ N$. It **reduces** to $M[x := N]$: the body with $N$ put in for every $x$. One such step is a **β-step**.
`);
    m("(λx. x) y", { work: true });
    md(r`
> [!try]
> $\lambda x.\, \lambda y.\, x$ takes two arguments. Which one does it give back? Predict $(\lambda x.\, \lambda y.\, x)\ a\ b$, then step through it.
`);
    m("(λx. λy. x) a b", { step: 0 });
    md(r`Application groups left, so here the identity is applied to $\lambda y.\, y$ first, and the result to $z$:`);
    m("(λx. x) (λy. y) z", { step: 0 });
    md(r`A redex can sit inside a function body; the engine reduces it there too (which redex goes first is lesson 5's question):`);
    m("λx. (λy. y) x", { work: true });
    sec("In Lean");
    md(r`This course builds an interpreter for the λ-calculus in Lean, a piece per lesson; each lesson's Lean sees the Lean of the lessons before it. First the terms: an inductive type with one constructor per kind of term.`);
    lean(r`/-- λ-terms with named variables: a variable, a function λx. body, an application f a. -/
inductive Term where
  | var : String → Term
  | lam : String → Term → Term
  | app : Term → Term → Term
  deriving Repr, DecidableEq, Inhabited

namespace Term

/-- Fully parenthesized, so the structure is plain. -/
def pretty : Term → String
  | var x => x
  | lam x b => s!"(λ{x}. {b.pretty})"
  | app f a => s!"({f.pretty} {a.pretty})"

def I : Term := lam "x" (var "x")
def K : Term := lam "x" (lam "y" (var "x"))
def ω : Term := lam "x" (app (var "x") (var "x"))

#eval (app K I).pretty

/-- The number of nodes: variables, λs and applications. -/
def size : Term → Nat
  | var _ => 1
  | lam _ b => 1 + b.size
  | app f a => 1 + f.size + a.size

end Term
open Term

example : K.size = 3 := rfl`);
    lx(`theorem size_pos (t : Term) : 0 < t.size := by`, r`Every term has at least one node. Prove it.`, `  cases t <;> simp [Term.size] <;> omega`, [
      r`Split into the three kinds of term with ‹cases t›.`,
      r`‹simp [Term.size]› unfolds the size; ‹omega› finishes the arithmetic. Combine them with ‹<;>›.`,
    ]);
    sec("Exercises");
    md(r`Reduce until no redex is left, and write the result. Answers are compared up to the names of bound variables, so $\lambda a.\, a$ is as good as $\lambda x.\, x$; an answer that still has a redex in it is sent back.`);
    ex("(λx. λy. y) a b", r`Reduce $(\lambda x.\, \lambda y.\, y)\ a\ b$.`, [r`Application groups left: first $(\lambda x.\, \lambda y.\, y)\ a$, which throws $a$ away.`]);
    ex("(λf. f a) (λx. x)", r`Reduce $(\lambda f.\, f\ a)\ (\lambda x.\, x)$.`, [r`Put $\lambda x.\, x$ for $f$, then reduce again.`]);
    ex("(λx. x x) (λy. y)", r`Reduce $(\lambda x.\, x\ x)\ (\lambda y.\, y)$.`, [r`$x$ is replaced by $\lambda y.\, y$ twice: $(\lambda y.\, y)\ (\lambda y.\, y)$.`]);
    ex("λf. λx. f (f x)", r`Write a function that takes $f$ and then $x$, and applies $f$ to $x$ twice.`, [
      r`Two parameters: $\lambda f.\, \lambda x.\, \ldots$`,
      r`Applying $f$ twice is $f\ (f\ x)$.`,
    ], { hide: true });
    md(r`
> [!summary]
> Terms are variables, functions and applications. A function of two arguments is a function returning a function, so application groups left; a λ reaches right. Computation is the β-step: a function applied to an argument becomes its body, with the argument put in.

In $\lambda x.\, x\ y$, the $x$ is the function's own. Where does $y$ come from? Lesson 2 sorts the variables a function owns from those it does not.
`);
  });

  add("02-free-bound.chalk", "Free and bound variables", "Placeholders and outside values: which variables a λ binds, which are free, and why the names of bound ones do not matter.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Free and bound variables");
    md(r`
> [!goal]
> Tell the variables a λ owns from the ones it does not, and see when renaming one is harmless.
`);
    md(r`What does $\lambda x.\, x\ y$ do? Given $a$ it gives $a\ y$. The $x$ is a placeholder for the argument. The $y$ is something else: a value from outside the function, which this term does not fix. Mathematics has the same two roles: in $\sum_{i=1}^{n} i\,k$ and $\int_0^1 x\,t\ dx$, the $i$ and the $x$ are placeholders, and $n$, $k$ and $t$ come from outside.`);
    md(r`
> [!try]
> $\sum_{j=1}^{n} j\,k$ means the same as $\sum_{i=1}^{n} i\,k$; renaming $k$ changes the meaning. In $\lambda x.\, x\ y$, which of $x$ and $y$ could you rename without changing what the function does?
`);
    sec("Bound and free");
    md(r`The answer is $x$: the λ owns it, and renaming it together with the λ changes nothing. The $y$ belongs to whoever supplies it.`);
    md(r`
> [!definition] Free and bound
> In $\lambda x.\, M$ the λ **binds** $x$: every $x$ in $M$ (not under another $\lambda x$) refers to it. An occurrence of a variable is **bound** when some λ above it has its name, and **free** otherwise. The free variables:
> $$FV(x) = \{x\}, \quad FV(\lambda x.\, M) = FV(M) \setminus \{x\}, \quad FV(M\ N) = FV(M) \cup FV(N).$$
> A term with no free variables is **closed**, a **combinator**.
`);
    md(r`Each clause says one thing: a variable alone is free; a λ takes its own variable out; an application has the free variables of both sides. The command ‹fv:› computes them and names the bound ones:`);
    m("fv: λx. x y", { work: true });
    md(r`The same name can be free in one place and bound in another. Here $x$ is bound on the left and free on the right, and $y$ the other way round, so both are listed as free and as bound:`);
    m("fv: (λx. x y) (λy. x y)");
    m("fv: λf. λx. f (f x)");
    sec("Renaming placeholders");
    md(r`So $\lambda x.\, x$ and $\lambda y.\, y$ are the same function: both give back what they get. Renaming a bound variable, everywhere it is bound, changes nothing. Now try it on $\lambda x.\, y$, the function that ignores its argument and gives $y$. Rename $x$ to $y$ and you get $\lambda y.\, y$, the identity: the new name caught the free $y$.`);
    md(r`
> [!definition] α-equivalence
> Renaming a bound variable, together with every occurrence it binds, to a name not free in its body gives the same function. Terms that differ only so are **α-equivalent**, and are treated as equal: $\lambda x.\, x$ and $\lambda y.\, y$ are, $\lambda x.\, y$ and $\lambda y.\, y$ are not.
`);
    md(r`‹alpha: s, t› decides it, by comparing the terms with their bound names removed (lesson 6 shows how):`);
    m("alpha: λx. λy. x y, λa. λb. a b", { work: true });
    m("alpha: λx. y, λy. y");
    md(r`Keep the failure in mind: lesson 3 meets it again, in the middle of a β-step.`);
    sec("In Lean");
    md(r`Free variables follow the definition clause by clause.`);
    lean(r`/-- The free variables: FV(x) = {x}, FV(λx. b) = FV(b) \ {x}, FV(f a) = FV(f) ∪ FV(a). -/
def freeVars : Term → List String
  | var x => [x]
  | lam x b => (freeVars b).filter (· != x)
  | app f a => freeVars f ++ freeVars a

#eval freeVars (lam "x" (app (var "x") (var "y")))
#eval freeVars K

/-- A term is closed (a combinator) when it has no free variables. -/
def closed (t : Term) : Bool := (freeVars t).isEmpty

example : closed K = true := by decide
example : closed (lam "x" (var "y")) = false := by decide`);
    lx(`theorem freeVars_lam_self (x : String) (b : Term) : x ∉ freeVars (lam x b) := by`, r`A λ binds its own variable: $x$ is never free in $\lambda x.\, b$.`, `  simp [freeVars]`, [
      r`Unfold ‹freeVars›: what does ‹filter (· != x)› leave out?`,
      r`‹simp [freeVars]› does it.`,
    ]);
    sec("Exercises");
    md(r`Answer ‹fv› questions with a set, like ‹{a, b}› (‹{}› for none), and ‹alpha› questions with ‹true› or ‹false›.`);
    ex("fv: λx. x y (λy. y z)", r`Which variables are free in $\lambda x.\, x\ y\ (\lambda y.\, y\ z)$?`, [r`The $y$ inside $\lambda y$ is bound there; the first $y$ is not under it.`]);
    ex("fv: (λx. λy. x) y", r`Which variables are free in $(\lambda x.\, \lambda y.\, x)\ y$?`, [r`The last $y$ is the argument, outside both λs.`]);
    ex("alpha: λx. λy. y x, λy. λx. x y", r`Are $\lambda x.\, \lambda y.\, y\ x$ and $\lambda y.\, \lambda x.\, x\ y$ α-equivalent?`, [r`Both take two arguments and apply the second to the first.`]);
    ex("alpha: λx. x y, λy. y y", r`Are $\lambda x.\, x\ y$ and $\lambda y.\, y\ y$ α-equivalent?`, [r`Renaming $x$ to $y$ would capture the free $y$.`]);
    md(r`
> [!summary]
> A λ binds its variable in its body; every other variable is free, a value from outside. Bound names can be changed at will, as long as no free variable gets captured. That is α-equivalence, and terms are equal up to it.

A β-step puts an argument into a body. What if the argument has a free $y$ and the body has a $\lambda y$? Lesson 3.
`);
  });

  add("03-substitution.chalk", "Substitution and capture", "The obvious substitution, two ways it goes wrong, and the renaming that fixes it.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Substitution and capture");
    md(r`
> [!goal]
> Find the rule for $M[x := N]$, the substitution a β-step does, by repairing the obvious rule where it fails.
`);
    md(r`A β-step turns $(\lambda x.\, M)\ N$ into "$M$ with $N$ put in for $x$". Writing that out looks like a formality: replace every $x$ in $M$ by $N$. It is not, and seeing why is the whole lesson.`);
    sec("Two ways the obvious rule fails");
    md(r`First failure: $((\lambda x.\, x)\ x)[x := y]$. Replacing every $x$ gives $(\lambda y.\, y)\ y$. But the $x$ in $\lambda x.\, x$ belongs to its own λ (lesson 2); only the last $x$ is free, so the answer is $(\lambda x.\, x)\ y$. Repair: replace only **free** occurrences, and stop at a λ that binds $x$ again. ‹subst: M, x := N› does it:`);
    m("subst: x y, x := λz. z", { work: true });
    m("subst: λx. x y, x := z", { work: true });
    md(r`Second failure, subtler. $\lambda y.\, x$ ignores its argument and gives $x$. Put $y$ in for $x$ with the repaired rule: $(\lambda y.\, x)[x := y] = \lambda y.\, y$, the identity.`);
    md(r`
> [!try]
> Predict both before running them. $(\lambda x.\, \lambda y.\, x)\ y\ a$ gives $y$ and then $a$ to a function that keeps its first argument. $(\lambda y.\, y)\ a$ is where the step $(\lambda y.\, x)[x := y] = \lambda y.\, y$ would lead.
`);
    m("(λx. λy. x) y a");
    m("(λy. y) a");
    md(r`The function keeps its first argument, $y$; the naive step led to $a$. The $y$ put in was free, a value from outside, but it landed under a $\lambda y$ and now means the parameter: it has been **captured**.`);
    md(r`
> [!try]
> How would you repair it? Lesson 2 has the tool.
`);
    md(r`The name of a bound variable does not matter, so move it out of the way first. $\lambda y.\, x$ is the same function as $\lambda y'.\, x$, and $(\lambda y'.\, x)[x := y] = \lambda y'.\, y$: a function that ignores its argument and gives $y$, as it should. The new name must be **fresh**: free neither in what is put in nor in the body.`);
    md(r`
> [!definition] Substitution
> $M[x := N]$ replaces the free occurrences of $x$ in $M$ by $N$:
> - $x[x := N] = N$, and $y[x := N] = y$ for another variable $y$;
> - $(M_1\ M_2)[x := N] = M_1[x := N]\ M_2[x := N]$;
> - $(\lambda x.\, M)[x := N] = \lambda x.\, M$: here $x$ is bound, so there is nothing to replace (the first repair);
> - $(\lambda y.\, M)[x := N] = \lambda y.\, M[x := N]$ when $y$ is not free in $N$;
> - otherwise rename $y$ first, to a fresh $z$: $\lambda z.\, M[y := z][x := N]$ (the second).
`);
    md(r`The engine does the renaming as its own step:`);
    m("subst: λy. x y, x := y", { work: true });
    m("subst: λy. λx. x y z, z := x y", { work: true });
    md(r`A β-step is a substitution, so it renames too:`);
    m("(λx. λy. x y) y", { work: true });
    sec("In Lean");
    md(r`The obvious substitution first, with the first repair. It captures:`);
    lean(r`/-- Substitution as it first comes to mind: put s for every free x, stopping under a binder named x. -/
def substNaive (x : String) (s : Term) : Term → Term
  | var y => if y = x then s else var y
  | lam y b => if y = x then lam y b else lam y (substNaive x s b)
  | app f a => app (substNaive x s f) (substNaive x s a)

-- (λy. x)[x := y] should ignore its argument and return the free y
#eval (substNaive "x" (var "y") (lam "y" (var "x"))).pretty`);
    lx(`theorem substNaive_self (x : String) (t : Term) : substNaive x (var x) t = t := by`, r`Substituting a variable for itself changes nothing. Prove it by induction on the term.`, `  induction t with
  | var y => by_cases h : y = x <;> simp [substNaive, h]
  | lam y b ih => by_cases h : y = x <;> simp [substNaive, h, ih]
  | app f a ihf iha => simp [substNaive, ihf, iha]`, [
      r`‹induction t with› gives a case per constructor, with induction hypotheses for the subterms.`,
      r`In the ‹var› and ‹lam› cases, split on ‹y = x› with ‹by_cases h : y = x›, then ‹simp [substNaive, h]› (add ‹ih› where there is one).`,
    ]);
    md(r`The real one renames. Renaming $y$ to $z$ is done with the naive substitution, so $z$ must avoid every name in the body, bound ones too: a $\lambda z$ inside would capture it. And its recursive call is on a renamed body, which is not a subterm, so Lean cannot see on its own that it stops: we say why (renaming keeps the size) and Lean checks it.`);
    lean(r`/-- A name not in avoid: x, x', x'', … (avoid is finite, so one of the first length + 1 is free). -/
def fresh (avoid : List String) (x : String) : String :=
  go x avoid.length
where
  go (c : String) : Nat → String
    | 0 => c
    | n + 1 => if c ∈ avoid then go (c ++ "'") n else c

/-- Every name in a term, bound or free. -/
def allVars : Term → List String
  | var x => [x]
  | lam x b => x :: allVars b
  | app f a => allVars f ++ allVars a

/-- Rename the variable y to z. -/
def rename (y z : String) (b : Term) : Term := substNaive y (var z) b

/-- Renaming keeps the size: the measure capture-avoiding substitution recurses on. -/
theorem size_rename (y z : String) (t : Term) : (rename y z t).size = t.size := by
  induction t with
  | var w => by_cases h : w = y <;> simp [rename, substNaive, h, Term.size]
  | lam w b ih => by_cases h : w = y <;> simp_all [rename, substNaive, Term.size]
  | app f a ihf iha => simp_all [rename, substNaive, Term.size]

/-- Capture-avoiding substitution t[x := s]. -/
def subst (x : String) (s : Term) : Term → Term
  | var y => if y = x then s else var y
  | app f a => app (subst x s f) (subst x s a)
  | lam y b =>
    if y = x then lam y b
    else if y ∈ freeVars s then
      let z := fresh (freeVars s ++ allVars b ++ [x]) y
      lam z (subst x s (rename y z b))
    else lam y (subst x s b)
termination_by t => t.size
decreasing_by all_goals simp_wf <;> simp [size_rename, Term.size] <;> omega

#eval (subst "x" (var "y") (lam "y" (var "x"))).pretty
-- the body binds y', so the fresh name is y''
#eval (subst "x" (var "y") (lam "y" (lam "y'" (app (var "x") (var "y"))))).pretty`);
    sec("Exercises");
    md(r`A ‹subst› answer is compared with the result up to the names of bound variables, and is not reduced: write the term the substitution gives.`);
    ex("subst: x (λx. x y), x := y", r`Compute $(x\ (\lambda x.\, x\ y))[x := y]$.`, [r`Only the first $x$ is free; the λ binds the others.`]);
    ex("subst: λz. x z, x := z", r`Compute $(\lambda z.\, x\ z)[x := z]$.`, [r`The binder $z$ would capture the $z$ put in: rename it first.`]);
    ex("subst: λy. x, x := λw. w", r`Compute $(\lambda y.\, x)[x := \lambda w.\, w]$.`, [r`$\lambda w.\, w$ has no free variables, so nothing can be captured.`]);
    ex("(λx. λy. y x) y", r`Reduce $(\lambda x.\, \lambda y.\, y\ x)\ y$ to normal form, with the renaming you invented.`, [r`The $y$ passed in is free; the $\lambda y$ would capture it. Rename the binder, say to $z$, first.`]);
    md(r`
> [!summary]
> Substitution replaces free occurrences only, and renames a binder that would capture a free variable of what is put in. Both rules come from the obvious rule failing, and together they are the whole of β-reduction's work.

With substitution settled, β-steps can be chained. Does the chain always end, and does it matter which redex goes first? Lesson 4.
`);
  });

  add("04-beta.chalk", "β-reduction and normal forms", "Chaining β-steps: where it stops, terms that never stop, why the order of steps cannot change the answer, and η.", ({ sec, md, m, ex, lean, lx }) => {
    sec("β-reduction and normal forms");
    md(r`
> [!goal]
> Reduce terms to normal form, meet terms that have none, and see why the order of the steps can decide whether you finish but never where.
`);
    md(r`Keep taking β-steps, and three questions come up at once. Does it stop? If it stops, is the end the same whichever redex you pick each time? And can the choice decide whether it stops at all?`);
    sec("Where it stops");
    md(r`
> [!definition] Normal form
> A term with no redex is in **normal form**: it cannot take a step, and it is the term's answer. A term **has** a normal form when some sequence of β-steps reaches one.
`);
    m("(λx. λy. y x) a (λz. z)", { step: 0 });
    md(r`‹S›, ‹K› and ‹I› are library combinators, unfolded in one δ-step: $S = \lambda x\ y\ z.\, x\ z\ (y\ z)$, $K = \lambda x\ y.\, x$, $I = \lambda x.\, x$. $S\ K\ K$ turns out to be the identity:`);
    m("S K K a", { work: true });
    sec("Terms that never stop");
    md(r`A β-step uses up a λ, but it also copies the argument once for each use of the parameter. So look for a term that, applied to itself, makes a copy of itself.`);
    md(r`
> [!try]
> $\omega = \lambda x.\, x\ x$ applies its argument to itself. What is $\omega\ \omega$ after one step?
`);
    md(r`The library calls $\omega$ ‹omega›. A step count after the strategy's name shows that many steps instead of refusing:`);
    m("normal 2: omega omega", { work: true });
    md(r`$\Omega = \omega\ \omega$ steps to itself, for ever. The engine gives up:`);
    m("omega omega");
    md(r`Triple instead of double, and the term grows as it goes, until the engine stops it:`);
    m("(λx. x x x) (λx. x x x)");
    sec("Does the order matter?");
    md(r`$(\lambda x.\, \lambda y.\, y)\ \Omega$ has two redexes: the whole term, and $\Omega$ inside it. Reduce $\Omega$ and you are back where you started, for ever. Reduce the outer one and $\Omega$ is thrown away, since $x$ is not used:`);
    m("normal: (λx. λy. y) (omega omega)", { work: true });
    md(r`So the order can decide **whether** you reach a normal form. Can it decide **which**? Take a term where both paths finish: $(\lambda x.\, x\ x)\ ((\lambda y.\, y)\ z)$. Outer redex first copies the inner redex and reduces it twice; inner first (‹applicative:›, lesson 5) reduces it once and copies the result.`);
    md(r`
> [!try]
> Predict both answers, and which path is shorter.
`);
    m("normal: (λx. x x) ((λy. y) z)", { work: true });
    m("applicative: (λx. x x) ((λy. y) z)", { work: true });
    md(r`Three steps one way, two the other, and the same end. That is no accident:`);
    md(r`
> [!theorem] Church–Rosser
> If $M$ reduces to $N_1$ and to $N_2$ (each in any number of steps), then $N_1$ and $N_2$ both reduce to some common $P$. So a term has **at most one** normal form, up to α: the order of the steps can change whether you get there, never where.
`);
    md(r`That is why a λ-term has a meaning, and why an exercise can compare normal forms.`);
    sec("η");
    md(r`$\lambda x.\, f\ x$ and $f$ are different terms, both in normal form. Yet applied to any $a$, both give $f\ a$. Should they count as equal?`);
    md(r`
> [!definition] η-reduction
> $\lambda x.\, f\ x$ reduces to $f$ when $x$ is not free in $f$. Adding this rule says that a function is determined by what it does (**extensionality**).
`);
    m("eta: λx. λy. f x y", { work: true });
    m("eta: λx. x x");
    md(r`$\lambda x.\, x\ x$ is not an η-redex: $x$ is free in the function part, so dropping the λ would change what $x$ means.`);
    sec("In Lean");
    md(r`A step contracts the leftmost-outermost redex; evaluation takes steps on fuel, because some terms never stop.`);
    lean(r`/-- One normal-order step: contract the leftmost-outermost redex, if there is one. -/
def betaStep : Term → Option Term
  | app (lam x b) a => some (subst x a b)
  | app f a =>
    match betaStep f with
    | some f' => some (app f' a)
    | none => (betaStep a).map (app f ·)
  | lam x b => (betaStep b).map (lam x ·)
  | var _ => none

/-- Take up to fuel steps. -/
def eval : Nat → Term → Term
  | 0, t => t
  | n + 1, t =>
    match betaStep t with
    | none => t
    | some t' => eval n t'

#eval (eval 10 (app (app K (var "a")) (var "b"))).pretty
#eval (eval 3 (app ω ω)).pretty`);
    lx(`theorem eval_normal (t : Term) (h : betaStep t = none) : ∀ n, eval n t = t := by`, r`A normal form stays put: evaluating it, with any fuel, gives it back.`, `  intro n
  cases n <;> simp [eval, h]`, [r`Introduce ‹n› and split ‹cases n›: no fuel, or some.`, r`‹simp [eval, h]› settles both.`]);
    sec("Exercises");
    ex("(λx. λy. x) y", r`Reduce $(\lambda x.\, \lambda y.\, x)\ y$ to normal form. (The trap: $\lambda y.\, y$ is wrong.)`, [r`Rename the inner binder first, say to $z$: $\lambda z.\, y$.`], { hide: true });
    ex("(λf. λx. f (f x)) (λy. y y)", r`Reduce $(\lambda f.\, \lambda x.\, f\ (f\ x))\ (\lambda y.\, y\ y)$ to normal form.`, [r`After the first step: $\lambda x.\, (\lambda y.\, y\ y)\ ((\lambda y.\, y\ y)\ x)$. Normal order then reduces the outer redex.`]);
    ex("(λx. λy. x) (λz. z) (omega omega)", r`$(\lambda x.\, \lambda y.\, x)\ (\lambda z.\, z)\ \Omega$ has a normal form. Choose your redexes well and find it.`, [r`Never touch $\Omega$: the function throws its second argument away.`]);
    ex("eta: λx. (λy. g y) x", r`Reduce $\lambda x.\, (\lambda y.\, g\ y)\ x$ with β and η.`, [r`$\lambda y.\, g\ y$ is an η-redex.`]);
    md(r`
> [!summary]
> A normal form is a term with no redex. Some terms have none, and some reach one only along the right path. By Church–Rosser a term has at most one normal form, so the order of steps decides whether you get there, never where. η adds extensionality: $\lambda x.\, f\ x$ is $f$.

If the order can decide whether we finish, which order should an interpreter use? Lesson 5.
`);
  });

  add("05-strategies.chalk", "Evaluation strategies", "Which redex first: normal order, call by name, call by value, applicative order, and a term where the choice decides whether you finish.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Evaluation strategies");
    md(r`
> [!goal]
> Compare the classic answers to "which redex first?": what each finds, where each stops, and what each costs.
`);
    md(r`An interpreter has to pick a redex by a fixed rule. Two rules come to mind, and every programming language picks one: evaluate the argument before the call, as $f(g(x))$ does in most languages; or hand the argument over as it is, and evaluate it only where it is used.`);
    md(r`
> [!try]
> $K = \lambda x.\, \lambda y.\, x$ throws its second argument away. Under each rule, what happens to $K\ I\ \Omega$?
`);
    sec("A term where the choice decides");
    md(r`Hand arguments over as they are, and $\Omega$ is never touched:`);
    m("normal: K I (omega omega)", { work: true });
    m("cbn: K I (omega omega)");
    md(r`Evaluate arguments first, and you never get past it. A step count shows how it goes round:`);
    m("cbv 4: K I (omega omega)", { work: true });
    m("applicative: K I (omega omega)");
    md(r`Normal order is the safe choice, always:`);
    md(r`
> [!theorem] Standardization
> If a term has a normal form, normal order reaches it.
`);
    md(r`The four classic strategies are the two rules, each with and without reducing inside a function body:`);
    md(r`
> [!definition] Strategies
> - **Normal order** (‹normal:›): the leftmost-outermost redex, also under λ, to the normal form.
> - **Call by name** (‹cbn:›): the leftmost-outermost redex, never under a λ, the argument passed unevaluated. It stops at a **weak head normal form**: a λ, or a variable applied to arguments.
> - **Call by value** (‹cbv:›): the function, then the argument, are reduced to **values** (a λ or a variable) before the call; never under a λ.
> - **Applicative order** (‹applicative:›): the leftmost-innermost redex, under λ too: call by value that goes all the way.
`);
    sec("Where they stop");
    md(r`Call by name and call by value do not look inside a λ: a function is already a result, and its body runs when it is called.`);
    m("cbn: λx. (λy. y) x");
    m("cbv: (λx. x) (λy. (λz. z) y)");
    sec("What they cost");
    md(r`
> [!try]
> In $(\lambda x.\, x\ x)\ ((\lambda y.\, y)\ z)$ the argument is used twice. Call by name copies it unevaluated; call by value evaluates it first. Predict where each stops.
`);
    m("cbn: (λx. x x) ((λy. y) z)", { work: true });
    m("cbv: (λx. x x) ((λy. y) z)", { work: true });
    md(r`Call by value did the argument's step once, first. Call by name copied the unevaluated argument, and stopped at $z\ ((\lambda y.\, y)\ z)$, a weak head normal form; normal order goes on into the copies and does the same step twice (lesson 4). Most languages call by value; Haskell calls by **need**: call by name that remembers an argument once it is evaluated, so it is done at most once, and never if unused.`);
    sec("In Lean");
    lean(r`/-- Call by value treats variables and λs as values. -/
def isValue : Term → Bool
  | app _ _ => false
  | _ => true

/-- One call-by-value step: the function, then the argument, become values before the call; never under a λ. -/
def cbvStep : Term → Option Term
  | app (lam x b) a =>
    if isValue a then some (subst x a b)
    else (cbvStep a).map (app (lam x b) ·)
  | app f a =>
    match cbvStep f with
    | some f' => some (app f' a)
    | none => (cbvStep a).map (app f ·)
  | _ => none

/-- Take up to fuel steps with any strategy. -/
def run (step : Term → Option Term) : Nat → Term → Term
  | 0, t => t
  | n + 1, t => match step t with
    | none => t
    | some t' => run step n t'

def KIΩ : Term := app (app K I) (app ω ω)
#eval (run betaStep 10 KIΩ).pretty   -- normal order: I
#eval (run cbvStep 10 KIΩ).pretty    -- call by value: still evaluating Ω`);
    lx(`theorem cbvStep_lam (x : String) (b : Term) : cbvStep (lam x b) = none := by`, r`Call by value does not reduce under a λ: a function takes no step.`, `  simp [cbvStep]`, [r`Unfold ‹cbvStep›: which clause does ‹lam x b› match?`]);
    sec("Exercises");
    md(r`Write the term the strategy stops at; it is compared up to bound names, not reduced further.`);
    ex("cbv: (λx. λy. y) ((λz. z) w)", r`Reduce $(\lambda x.\, \lambda y.\, y)\ ((\lambda z.\, z)\ w)$ by value.`, [r`The argument is reduced first, to $w$; then the call.`]);
    ex("cbn: (λx. λy. x) ((λz. z) w)", r`Reduce $(\lambda x.\, \lambda y.\, x)\ ((\lambda z.\, z)\ w)$ by name. Is the argument ever evaluated?`, [r`The argument goes in unevaluated, under $\lambda y$, where call by name does not look.`]);
    ex("cbn: (λx. x x) ((λy. y) z)", r`Reduce $(\lambda x.\, x\ x)\ ((\lambda y.\, y)\ z)$ by name. Where does it stop?`, [r`The argument goes in unevaluated, twice. Then the head is reduced, and only the head.`]);
    ex("cbn: λx. (λy. y) x", r`Reduce $\lambda x.\, (\lambda y.\, y)\ x$ by name.`, [r`Call by name does not reduce under a λ.`]);
    md(r`
> [!note] Application: laziness in real languages
> JavaScript calls by value, except in ‹&&›, ‹||› and ‹if›; Haskell calls by need. [Laziness in real languages](#course=lambda&lesson=5&app=1), an optional notebook beside this lesson, finds these strategies in real code, with thunks and sharing.
`);
    md(r`
> [!summary]
> A strategy answers "which redex first?". Normal order finds every normal form there is. Call by name and call by value stop at functions; call by value evaluates arguments first, once, and can loop on an argument nobody needs.

Every strategy here renames bound variables to substitute, and lesson 2 had to compare terms up to renaming. Names are a nuisance: can we do without them? Lesson 6.
`);
  });

  app("05a-laziness.chalk", "Laziness in real languages", "Every language picks a strategy: arguments first in JavaScript, &&, || and if as the exceptions that run by name, thunks to delay by hand, and Haskell's call by need, which shares what it evaluates.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Laziness in real languages");
    md(r`
> [!goal]
> Find lesson 5's strategies in languages you may use: call by value in JavaScript, the few places where it calls by name, thunks that delay an argument by hand, and Haskell's call by need.
`);
    md(r`An application of lesson 5, outside the course's order: nothing later depends on it. It uses lesson 5's strategies (‹cbv:›, ‹cbn:›, ‹normal:›, ‹applicative:›) and, in its last section, the Lean of lessons 1 to 5. The code is JavaScript and Haskell; you need only read it.`);
    sec("Arguments first");
    md(r`JavaScript, Python, Java, C and most other languages call by value: in ‹f(g(x))›, ‹g(x)› is computed before ‹f› starts. So a function that ignores an argument still waits for it:

‹‹‹js
const K = (x) => (y) => x;        // λx. λy. x
function spin() { return spin(); } // never returns: Ω

K(1)(spin());                      // never returns: spin() runs before K sees it
‹‹‹

This is lesson 5's $K\ I\ \Omega$. Call by value goes round $\Omega$ for as many steps as you give it; call by name never looks at it:`.replace(/‹‹‹/g, "```"));
    m("cbv 6: K I (omega omega)");
    m("cbn: K I (omega omega)");
    sec("Where a strict language calls by name");
    md(r`Every call-by-value language still has a few constructs that do *not* evaluate everything first: ‹&&›, ‹||›, ‹? :› and ‹if›. Their right-hand side, or their other branch, is evaluated only when it is needed:

‹‹‹js
user !== null && user.isAdmin        // fine when user is null: the right side is never evaluated
const and = (a, b) => (a ? b : false);
and(user !== null, user.isAdmin)     // a TypeError when user is null: both arguments come first
‹‹‹

That is why ‹&&› cannot be written as an ordinary function in JavaScript. Lesson 7's ‹and› is an ordinary function, and shows the same thing: by value, the argument nobody needs runs first, and never finishes; by name, the answer comes at once.`.replace(/‹‹‹/g, "```"));
    m("cbv 6: and false (omega omega)");
    m("cbn: and false (omega omega)", { work: true });
    md(r`The same goes for ‹if›: as a function, it evaluates both branches before choosing one.`);
    m("cbv 6: if true a (omega omega)");
    m("cbn: if true a (omega omega)");
    sec("Thunks: call by name by hand");
    md(r`
> [!definition] Thunk
> A **thunk** is an argument wrapped in a function of nothing: ‹() => spin()› in JavaScript, $\lambda d.\, \Omega$ here (the $d$ is never used). A λ is already a value, so call by value passes it on untouched; the code that wants the argument calls the thunk, and only then is it evaluated.
`);
    md(r`Wrapped in a thunk, $\Omega$ no longer stops call by value:`);
    m("cbv: K I (λd. omega omega)", { work: true });
    md(r`A lazy ‹if› takes its branches as thunks and calls only the one it chooses. Here the chosen branch is forced by applying it to $I$, any argument would do:

‹‹‹js
const lazyIf = (b, t, e) => (b ? t : e)();
lazyIf(true, () => "a", () => spin());   // "a": the other thunk is never called
‹‹‹`.replace(/‹‹‹/g, "```"));
    m("cbv: if true (λd. a) (λd. omega omega) I", { work: true });
    md(r`Thunks are everywhere once you look: a logger that takes ‹() => describe(state)› so that the description is built only when the message is printed, a default value computed only if it is missing, and lesson 8's $Z$, which is $Y$ with the self-application put inside a λ so that call by value does not unfold it forever.`);
    sec("Call by need: sharing");
    md(r`Call by name never evaluates an argument nobody uses, but it evaluates one that is used three times three times. Call by value is the other way round. Count the β-steps of each strategy's work on an argument used three times:`);
    m("normal: (λx. f x x x) ((λy. y) ((λy. y) v))", { work: true });
    m("applicative: (λx. f x x x) ((λy. y) ((λy. y) v))", { work: true });
    md(r`Seven steps by name (the argument's two steps, once per copy, and the call), three by value. Now an argument nobody uses:`);
    m("normal: (λx. f) ((λy. y) ((λy. y) v))", { work: true });
    m("applicative: (λx. f) ((λy. y) ((λy. y) v))", { work: true });
    md(r`One step by name, three by value. Neither is best in both.`);
    md(r`
> [!definition] Call by need
> **Call by need** passes the argument unevaluated, like call by name, and evaluates it the first time it is used; then it *remembers* the value, so that every other use gets it at no cost. An argument is evaluated at most once, and never if it is unused: three steps in the first example, one in the second. Haskell calls by need.
`);
    md(r`
‹‹‹haskell
square x = x * x
square (expensive 10)    -- expensive 10 is computed once, when * first needs x
const 1 (expensive 10)   -- never computed
take 3 (repeat 7)        -- [7,7,7]: an infinite list, of which only three cells are ever built
‹‹‹

In JavaScript, call by need is a thunk that remembers:

‹‹‹js
function lazy(f) {
  let done = false, value;
  return () => { if (!done) { value = f(); done = true; } return value; };
}
const x = lazy(() => expensive(10));
x() * x();               // expensive runs once
‹‹‹`.replace(/‹‹‹/g, "```"));
    md(r`
> [!mistake]
> The strategies in this course copy terms when they substitute, so none of them shares: sharing needs a place where the value is kept, and a λ-term has none. Implementations of Haskell reduce *graphs* instead, in which the three copies of $x$ are three pointers to one node, and evaluating that node once updates it for all three.
`);
    sec("In Lean");
    md(r`Lean evaluates by value too. Its ‹&&›, ‹||› and ‹if› are the short-circuiting exceptions, and an ordinary function can take a thunk, of type ‹Unit → Bool›, to get the same behaviour. Lean must know that a function stops before it lets you use it in a proof; ‹partial› gives a function it cannot check, such as one that never stops, and promises nothing about it. It is never run below.`);
    lean(r`/-- "and" with its second argument as a thunk: forced only when the first is true. -/
def andLazy (a : Bool) (b : Unit → Bool) : Bool :=
  match a with
  | false => false
  | true => b ()

/-- A function that never returns: Ω in Lean. -/
partial def spin (u : Unit) : Bool := spin u

#eval andLazy false (fun _ => spin ())   -- false: the thunk is never forced

theorem andLazy_false (b : Unit → Bool) : andLazy false b = false := rfl

/-- Lesson 5's interpreter: by value, K I applied to a thunk of Ω finishes. -/
def KIthunk : Term := app (app K I) (lam "d" (app ω ω))
#eval (run cbvStep 10 KIthunk).pretty`);
    md(r`‹Thunk› is Lean's built-in remembering thunk: the first ‹get› computes the value, and later ones return it.`);
    lean(r`def bigSum : Thunk Nat := Thunk.mk fun _ => (List.range 1001).foldl (· + ·) 0

#eval bigSum.get + bigSum.get   -- the sum is computed once`);
    lx(r`theorem orLazy_spec (b : Unit → Bool) : orLazy true b = true ∧ orLazy false b = b () := by`, r`Define ‹orLazy›, an "or" whose second argument is a thunk: when the first is ‹true›, the answer is ‹true› without forcing the thunk. The check below it fails until your definition is written.`, r`  constructor <;> rfl`, [
      r`Match on ‹a›, as ‹andLazy› does: ‹true› gives ‹true›, ‹false› gives whatever the thunk gives, ‹b ()›.`,
      r`With that definition both sides of each equation compute to the same thing: ‹constructor› splits the ∧, and ‹rfl› closes each half.`,
    ], { start: "  constructor <;> rfl", def: { start: "def orLazy (a : Bool) (b : Unit → Bool) : Bool := sorry", solution: "def orLazy (a : Bool) (b : Unit → Bool) : Bool :=\n  match a with\n  | true => true\n  | false => b ()", forbid: ["||", "or"] } });
    lx(r`theorem andLazy_true (b : Unit → Bool) : andLazy true b = b () := by`, r`Prove that ‹andLazy true b› is whatever the thunk gives.`, r`  rfl`, [r`Unfold ‹andLazy› on ‹true›: it is ‹b ()›, by definition.`]);
    sec("Exercises");
    md(r`Write the term the strategy stops at; it is compared up to bound names, not reduced further.`);
    ex("cbv: K a (λd. omega omega)", r`Call by value, with $\Omega$ in a thunk: reduce $K\ a\ (\lambda d.\, \Omega)$ by value.`, [r`$\lambda d.\, \Omega$ is a λ, so it is a value already: the call can go ahead.`]);
    ex("cbn: or true (omega omega)", r`Reduce $\mathsf{or}\ \mathsf{true}\ \Omega$ by name. Does $\Omega$ run?`, [r`$\mathsf{or}\ p\ q$ is $p\ p\ q$: with $p$ true, it keeps the first of $p$ and $q$.`]);
    ex("cbv: if false (λd. omega omega) (λd. b) I", r`A lazy ‹if› by value: reduce $\mathsf{if}\ \mathsf{false}\ (\lambda d.\, \Omega)\ (\lambda d.\, b)\ I$.`, [r`$\mathsf{if}$ chooses the second thunk without calling either; applying the chosen one to $I$ calls it.`]);
    md(r`
> [!summary]
> Most languages call by value, with ‹&&›, ‹||›, ‹? :› and ‹if› as the places where they call by name. A thunk, an argument wrapped in a function of nothing, is call by name by hand: a λ is a value, so it waits. Call by need is call by name that remembers: an argument evaluated at most once, and never if unused. Haskell calls by need, sharing values in a graph that a λ-term cannot express.
`);
  });

  add("06-de-bruijn.chalk", "De Bruijn indices", "Terms without bound names: point at a variable's binder by counting λs, and α-equivalence becomes equality.", ({ sec, md, m, ex, lean, lx }) => {
    sec("De Bruijn indices");
    md(r`
> [!goal]
> Write terms without bound names, so that α-equivalent terms are literally equal.
`);
    md(r`Names have cost us twice: substitution must rename to avoid capture (lesson 3), and $\lambda x.\, \lambda y.\, x$ and $\lambda a.\, \lambda b.\, a$ are one function with two spellings (lesson 2). Could every function have just one?`);
    md(r`
> [!try]
> What does a bound variable tell you? Only which λ it belongs to. How could you say that without a name?
`);
    sec("Counting instead of naming");
    md(r`Point at the binder by counting: replace each bound variable by how many λs it must step out past to reach its binder, $0$ for the nearest. The λs no longer need names. In $\lambda x.\, \lambda y.\, x$, the $x$ steps out past $\lambda y$ to reach $\lambda x$: one. So the term is $\lambda.\, \lambda.\, 1$, and so is $\lambda a.\, \lambda b.\, a$.`);
    md(r`
> [!definition] De Bruijn indices
> Replace each bound variable by the number of λs between it and its binder: $0$ for the nearest. The λs lose their names. A free variable keeps its name.
`);
    m("db: λx. λy. x", { work: true });
    md(r`
> [!try]
> Work out $\lambda f.\, \lambda x.\, f\ (f\ x)$ and $\lambda x.\, \lambda y.\, x\ (\lambda z.\, z\ y)$ before running them.
`);
    m("db: λf. λx. f (f x)");
    m("db: λx. λy. x (λz. z y)");
    md(r`An index counts from where the variable stands, so it is not a label: the same variable gets different numbers at different depths, and different variables can share one.`);
    m("db: λx. x (λy. x)");
    m("db: λx. x (λy. y)");
    sec("α-equivalence is equality");
    md(r`Two terms are α-equivalent exactly when their de Bruijn forms are equal: there are no bound names left to differ. That is how ‹alpha:› decides.`);
    m("alpha: λx. λy. x (λz. z y), λa. λb. a (λc. c b)", { work: true });
    md(r`The View menu's de Bruijn indices shows every λ-cell's result, and every step, this way.`);
    sec("The price: shifting");
    md(r`Without names nothing can be captured, so substitution never renames. It has its own bookkeeping instead. In $\lambda z.\, (\lambda x.\, \lambda y.\, x)\ z$ the β-step gives $\lambda z.\, \lambda y.\, z$. Watch the $z$:`);
    m("db: λz. (λx. λy. x) z");
    m("db: λz. λy. z");
    md(r`As an argument it was $0$; put under $\lambda y$ it is $1$, one more λ away from its binder. A term moved under a λ must have its free indices raised: **shifting**.`);
    sec("In Lean");
    md(r`An interpreter on de Bruijn terms needs no renaming and no fresh names; it shifts instead.`);
    lean(r`/-- De Bruijn terms: a bound variable is the number of λs between it and its binder. -/
inductive DB where
  | bvar : Nat → DB
  | free : String → DB
  | lam : DB → DB
  | app : DB → DB → DB
  deriving Repr, DecidableEq

/-- Translate, keeping the binders in scope innermost first. -/
def toDB (ctx : List String) : Term → DB
  | var x => match ctx.idxOf? x with
    | some i => .bvar i
    | none => .free x
  | lam x b => .lam (toDB (x :: ctx) b)
  | app f a => .app (toDB ctx f) (toDB ctx a)

/-- α-equivalence: the same term up to the names of bound variables. -/
def alphaEq (s t : Term) : Bool := toDB [] s == toDB [] t

#eval toDB [] K
example : alphaEq (lam "x" (var "x")) (lam "y" (var "y")) = true := by decide
example : alphaEq (lam "x" (var "y")) (lam "y" (var "y")) = false := by decide

/-- Shift the free indices (those ≥ c) by d. -/
def DB.shift (d : Nat) (c : Nat) : DB → DB
  | bvar n => if n ≥ c then bvar (n + d) else bvar n
  | free x => free x
  | lam b => lam (shift d (c + 1) b)
  | app f a => app (shift d c f) (shift d c a)

example : (DB.lam (.bvar 1)).shift 1 0 = .lam (.bvar 2) := by decide`);
    lx(`theorem DB.shift_zero (c : Nat) (t : DB) : t.shift 0 c = t := by`, r`Shifting by zero changes nothing. Prove it by induction; the cutoff ‹c› changes under a λ, so generalize it.`, `  induction t generalizing c with
  | bvar n => simp [DB.shift]
  | free x => rfl
  | lam b ih => simp [DB.shift, ih]
  | app f a ihf iha => simp [DB.shift, ihf, iha]`, [
      r`‹induction t generalizing c with› lets the hypothesis for the body hold at ‹c + 1›.`,
      r`Each case is ‹simp [DB.shift]›, with the induction hypotheses where there are some; ‹free› is ‹rfl›.`,
    ]);
    sec("Exercises");
    md(r`Answer with ‹true› or ‹false›; write both terms with indices first.`);
    ex("alpha: λx. λy. y (λz. x), λa. λb. b (λb. a)", r`Are $\lambda x.\, \lambda y.\, y\ (\lambda z.\, x)$ and $\lambda a.\, \lambda b.\, b\ (\lambda b.\, a)$ α-equivalent?`, [r`The inner $x$ and $a$ each step out past two λs: both are $\lambda.\, \lambda.\, 0\ (\lambda.\, 2)$.`]);
    ex("alpha: λx. λy. x, λy. λx. x", r`Are $\lambda x.\, \lambda y.\, x$ and $\lambda y.\, \lambda x.\, x$ α-equivalent?`, [r`In indices: $\lambda.\, \lambda.\, 1$ and $\lambda.\, \lambda.\, 0$.`]);
    ex("alpha: λx. x (λy. x), λa. a (λa. a)", r`Are $\lambda x.\, x\ (\lambda y.\, x)$ and $\lambda a.\, a\ (\lambda a.\, a)$ α-equivalent?`, [r`In the second, the inner $a$ belongs to the inner λ.`]);
    md(r`
> [!summary]
> De Bruijn indices point at a binder by counting the λs in between. Bound names disappear, so α-equivalent terms are equal, and substitution shifts indices instead of renaming.

Back to lesson 1's question: with only functions, where are the numbers? Lesson 7.
`);
  });

  add("07-church.chalk", "Church encodings", "A thing is what you can do with it: booleans that choose, numerals that iterate, pairs, the predecessor puzzle, and lists.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Church encodings");
    md(r`
> [!goal]
> Build booleans, numbers and pairs out of functions, by asking what each one is for.
`);
    md(r`Lesson 1 promised that functions are enough, yet there is no $\mathsf{true}$ here and no $3$. To build them, ask what you **do** with a thing, and let the thing be that doing: a thing is what you can do with it.`);
    sec("Booleans choose");
    md(r`What do you do with a boolean? Choose: "if $b$ then $x$ else $y$". So let the boolean be the chooser: $b\ x\ y$ should be $x$ when $b$ is true, and $y$ when it is false.`);
    md(r`
> [!try]
> Write $\mathsf{true}$ and $\mathsf{false}$: each takes two arguments.
`);
    md(r`
> [!definition] Church booleans
> $\mathsf{true} = \lambda t.\, \lambda f.\, t$ keeps the first, and $\mathsf{false} = \lambda t.\, \lambda f.\, f$ the second. Then $\mathsf{if}\ b\ x\ y$ is just $b\ x\ y$, and $\mathsf{not}\ b = b\ \mathsf{false}\ \mathsf{true}$.
`);
    md(r`The library has ‹true›, ‹false›, ‹if›, ‹not›, ‹and›, ‹or›. Names are unfolded in one δ-step; the result is read back when it is a boolean or a numeral.`);
    m("if true a b", { work: true });
    md(r`$\mathsf{and}\ p\ q$ is "if $p$ then $q$ else false"; the library writes the "false" as $p$, which is false in that branch: $\lambda p.\, \lambda q.\, p\ q\ p$.`);
    m("and true false");
    md(r`A definition, ‹name := term›, is there for the cells after it. Exclusive or: if $p$, the opposite of $q$, else $q$:`);
    m("xor := λp. λq. p (not q) q");
    m("xor true false");
    m("xor true true");
    md(r`$\mathsf{false}$ and $0$ (below) are the same term, $\lambda t.\, \lambda f.\, f$: the reading names it as the numeral.`);
    sec("Numerals iterate");
    md(r`What do you do with a natural number $n$? Do something $n$ times. So let $n$ be that: given $f$ and $x$, it applies $f$ to $x$, $n$ times.`);
    md(r`
> [!definition] Church numerals
> $n$ is the function that applies $f$ to $x$ $n$ times: $0 = \lambda f.\, \lambda x.\, x$, $1 = \lambda f.\, \lambda x.\, f\ x$, $2 = \lambda f.\, \lambda x.\, f\ (f\ x)$, and so on. In a λ-term a digit is its numeral.
`);
    m("λf. λx. f (f (f x))");
    md(r`
> [!try]
> Write $\mathsf{succ}$: given $n$, apply $f$ once more than $n$ does. Then $\mathsf{add}\ m\ n$: apply $f$ $n$ times, then $m$ more.
`);
    md(r`$n\ f\ x$ is $f$ applied $n$ times, so $\mathsf{succ} = \lambda n.\, \lambda f.\, \lambda x.\, f\ (n\ f\ x)$, and $\mathsf{add} = \lambda m.\, \lambda n.\, \lambda f.\, \lambda x.\, m\ f\ (n\ f\ x)$: start from $n\ f\ x$ and apply $f$ $m$ more times. ($\lambda n.\, \lambda f.\, \lambda x.\, n\ f\ (f\ x)$, one extra $f$ first instead of last, is a successor just as good.) These are the library's:`);
    m("succ 2", { work: true });
    m("add 2 3");
    md(r`Multiplying is iterating an iteration: $\mathsf{mul}\ m\ n = \lambda f.\, m\ (n\ f)$ does "$f$, $n$ times" $m$ times. And $\mathsf{pow}\ m\ n = n\ m$: $n$ copies of "do it $m$ times", composed.`);
    m("mul 2 3");
    m("pow 2 3");
    md(r`So a function that applies its argument twice is the numeral 2, and applying it to itself applies four times:`);
    m("twice := λf. λx. f (f x)");
    m("twice twice succ 0");
    sec("The predecessor: a puzzle");
    md(r`Subtracting one looks easy and is not. A numeral can apply $f$; it can never undo it. Church himself at first doubted it could be done; his student Kleene found how.`);
    md(r`
> [!try]
> How do you get $n - 1$ from something that can only go forward $n$ times? A hint: go forward, but carry where you were one step ago.
`);
    md(r`Carrying two numbers needs a pair, and a pair is what you do with it: hand both to a selector.`);
    md(r`
> [!definition] Pairs
> $\mathsf{pair}\ a\ b = \lambda s.\, s\ a\ b$ holds $a$ and $b$ until a selector comes: $\mathsf{fst}\ p = p\ \mathsf{true}$ and $\mathsf{snd}\ p = p\ \mathsf{false}$.
`);
    m("fst (pair a b)", { work: true });
    md(r`Kleene's trick: start at $(0, 0)$ and step $(a, b) \mapsto (b, b + 1)$, so $(0, 0) \to (0, 1) \to (1, 2) \to (2, 3) \to \cdots$. The first place lags one behind the second, so after $n \geq 1$ steps it holds $n - 1$; with no steps it holds $0$, which is as close as the naturals get to $0 - 1$.`);
    m("pred := λn. fst (n (λp. pair (snd p) (succ (snd p))) (pair 0 0))");
    m("pred 3");
    md(r`Subtraction is then a predecessor iterated: $\mathsf{sub}\ m\ n$ applies $\mathsf{pred}$ to $m$, $n$ times. And $\mathsf{iszero}\ n = n\ (\lambda y.\, \mathsf{false})\ \mathsf{true}$: one application of "make it false" is enough to spoil $\mathsf{true}$.`);
    m("sub := λm. λn. n pred m");
    m("sub 3 1");
    m("iszero (pred 1)");
    sec("Lists fold");
    md(r`What do you do with a list? Walk it: combine each head with the result for the rest, and say what to give for the empty list. So a list is its own fold.`);
    md(r`
> [!definition] Church lists
> Given what to do with a head and the rest ($c$) and what to give for the empty list ($n$), a list does it: $\mathsf{nil} = \lambda c.\, \lambda n.\, n$ and $\mathsf{cons}\ h\ t = \lambda c.\, \lambda n.\, c\ h\ (t\ c\ n)$, so $[1, 2]$ is $\lambda c.\, \lambda n.\, c\ 1\ (c\ 2\ n)$.
`);
    m("nil := λc. λn. n");
    m("cons := λh. λt. λc. λn. c h (t c n)");
    md(r`($\mathsf{nil}$ is $\lambda c.\, \lambda n.\, n$ again: the same term as $0$ and $\mathsf{false}$.) Folding with $\mathsf{add}$ from $0$ sums a list, and counting the heads gives its length:`);
    m("cons 1 (cons 2 nil) add 0");
    m("length := λl. l (λh. λr. succ r) 0");
    m("length (cons a (cons b (cons c nil)))");
    sec("In Lean");
    md(r`Lean is typed, so a Church numeral is used at one type at a time; inside that type it is iteration.`);
    lean(r`/-- The Church numeral n at one type: apply f to x, n times. -/
def church {α : Type} : Nat → (α → α) → α → α
  | 0, _, x => x
  | n + 1, f, x => f (church n f x)

#eval church 3 (· + 1) 0
#eval church 3 (· ++ "!") "hi"`);
    lx(`theorem church_add {α : Type} (f : α → α) (x : α) : ∀ m n, church (m + n) f x = church m f (church n f x) := by`, r`Adding numerals is composing: $m + n$ applications are $n$ and then $m$ more. Prove it by induction on $m$.`, `  intro m n
  induction m with
  | zero => simp [church]
  | succ k ih => rw [Nat.succ_add]; simp [church, ih]`, [
      r`‹intro m n›, then ‹induction m with›.`,
      r`In the successor case ‹(k + 1) + n› is not syntactically ‹(k + n) + 1›: rewrite with ‹Nat.succ_add› first, then ‹simp [church, ih]›.`,
    ]);
    sec("Exercises");
    md(r`Answer with a numeral or a boolean by name, or with the λ-term. A cell that starts with a digit is read as arithmetic, so the last two questions name their strategy, ‹normal:›.`);
    ex("pred 2", r`Reduce $\mathsf{pred}\ 2$.`, [r`Two steps of the pair counter: $(0, 0) \to (0, 1) \to (1, 2)$.`]);
    ex("or false (not false)", r`Reduce $\mathsf{or}\ \mathsf{false}\ (\mathsf{not}\ \mathsf{false})$.`, [r`$\mathsf{not}\ \mathsf{false}$ is $\mathsf{true}$.`]);
    ex("snd (pair 1 (succ 1))", r`Reduce $\mathsf{snd}\ (\mathsf{pair}\ 1\ (\mathsf{succ}\ 1))$.`, []);
    ex("cons 1 (cons 1 (cons 1 nil)) add 0", r`Sum the list $[1, 1, 1]$: reduce $\mathsf{cons}\ 1\ (\mathsf{cons}\ 1\ (\mathsf{cons}\ 1\ \mathsf{nil}))\ \mathsf{add}\ 0$.`, [r`The list puts $\mathsf{add}$ between its elements and $0$ at the end: $1 + (1 + (1 + 0))$.`]);
    ex("normal: 3 not true", r`A numeral is a loop. Reduce $3\ \mathsf{not}\ \mathsf{true}$.`, [r`It applies $\mathsf{not}$ to $\mathsf{true}$ three times.`]);
    ex("normal: 2 (add 3) 0", r`Reduce $2\ (\mathsf{add}\ 3)\ 0$. Which operation on 2 and 3 have you invented?`, [r`It applies "add 3" to 0, twice.`]);
    md(r`
> [!note] Application: callbacks and currying
> JavaScript's ‹x => y => x + y› is a λ-term. [Callbacks and currying](#course=lambda&lesson=7&app=1), an optional notebook beside this lesson, reads currying, partial application, ‹map›, ‹compose› and callbacks as λ-terms, and finds Church encodings to be callbacks.
`);
    md(r`
> [!summary]
> A thing is what you can do with it: booleans choose, numerals iterate, pairs wait for a selector, lists are their own folds. Arithmetic is iteration of iterations, and the predecessor is a counter carried in a pair.

Every loop here is a numeral, which knows in advance how many times to run. A loop that runs until it is done needs a function that calls itself. With no names, how can a function refer to itself? Lesson 8.
`);
  });

  app("07a-callbacks-currying.chalk", "Callbacks and currying", "JavaScript's arrow functions as λ-terms: curried functions and partial application, functions that take functions (map, compose), and callbacks and continuation passing, which Church encodings were all along.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Callbacks and currying");
    md(r`
> [!goal]
> Read JavaScript's functions as λ-terms: curry and partially apply them, pass functions to functions, and see callbacks and continuation passing in lesson 7's encodings.
`);
    md(r`An application of lesson 7, outside the course's order: nothing later depends on it. It uses lesson 7's library (numerals, ‹add›, ‹mul›, ‹succ›, ‹pair›, ‹fst›, ‹snd›) and, in its last section, a little Lean. The code is JavaScript; you need only read it.`);
    sec("Arrow functions are λs");
    md(r`JavaScript's ‹x => x + 1› is $\lambda x.\, x + 1$, written with an arrow. A function of two arguments can be written two ways:

‹‹‹js
const add2 = (x, y) => x + y;      // takes both at once
const add = (x) => (y) => x + y;   // takes x, and returns a function waiting for y
add(2)(3);                         // 5
‹‹‹

The second is how every function of two arguments looks in the λ-calculus: $\lambda x.\, \lambda y.\, \ldots$, a function returning a function. Turning the first form into the second is **currying**, after Haskell Curry (Moses Schönfinkel found it first).`.replace(/‹‹‹/g, "```"));
    sec("Partial application");
    md(r`A curried function can be given one argument now and the other later. ‹add(1)› is not an error and not a number: it is a function, waiting for ‹y›.

‹‹‹js
const inc = add(1);        // a function
inc(2);                    // 3
[1, 2, 3].map(add(10));    // [11, 12, 13]
‹‹‹

The library's ‹add› is curried, so $\mathsf{add}\ 1$ reduces to a function waiting for $n$:`.replace(/‹‹‹/g, "```"));
    m("normal: add 1", { work: true });
    m("inc := add 1");
    m("inc 2");
    md(r`A function on pairs and a curried function carry the same information, and each turns into the other. With lesson 7's pairs:

‹‹‹js
const curry = (f) => (a) => (b) => f([a, b]);
const uncurry = (f) => ([a, b]) => f(a)(b);
‹‹‹`.replace(/‹‹‹/g, "```"));
    m("curry := λf. λa. λb. f (pair a b)");
    m("uncurry := λf. λp. f (fst p) (snd p)");
    m("uncurry add (pair 2 3)");
    m("curry (uncurry add) 2 3");
    sec("Functions that take functions");
    md(r`A function that takes a function, or returns one, is called **higher-order**. In the λ-calculus there is nothing else: every argument is a function. Three that every language has:

‹‹‹js
const compose = (f) => (g) => (x) => f(g(x));   // g, then f
const flip = (f) => (a) => (b) => f(b)(a);       // the arguments swapped
xs.map(f);                                      // f on every element
‹‹‹`.replace(/‹‹‹/g, "```"));
    m("compose := λf. λg. λx. f (g x)");
    m("double := mul 2");
    m("compose succ double 3", { work: true });
    m("flip := λf. λa. λb. f b a");
    m("fst (flip pair a b)");
    md(r`A Church list is its own fold (lesson 7), so $\mathsf{map}$ hands the fold a combining step that applies $f$ to each head first. This notebook has its own names, so the list is defined again:`);
    m("nil := λc. λn. n");
    m("cons := λh. λt. λc. λn. c h (t c n)");
    m("map := λf. λl. λc. λn. l (λh. λr. c (f h) r) n");
    md(r`Double every element of $[1, 2, 3]$, then sum, by folding with $\mathsf{add}$ from $0$:`);
    m("map double (cons 1 (cons 2 (cons 3 nil))) add 0");
    sec("Callbacks and continuations");
    md(r`A **callback** is a function you hand over, to be called later with a result. Node's ‹readFile(path, (err, data) => …)› does not return the file: it calls you back with it.`);
    md(r`
> [!definition] Continuation-passing style
> In **continuation-passing style** a function does not return its result; it takes one more argument $k$, the **continuation**, "what to do next", and calls it with the result. Returning $3$ becomes $\lambda k.\, k\ 3$.
`);
    m("withThree := λk. k 3");
    m("withThree succ");
    md(r`Adding, in that style, takes its two numbers and a continuation. Doing two additions in a row nests the second inside the first's continuation:

‹‹‹js
const addk = (a, b, k) => k(a + b);
addk(1, 2, (s) => addk(s, 3, (t) => t));   // 6
‹‹‹

The nesting, a step deeper for every step taken, is "callback hell"; promises and ‹async›/‹await› are ways of writing the same continuations flat.`.replace(/‹‹‹/g, "```"));
    m("addk := λa. λb. λk. k (add a b)");
    m("addk 1 2 (λs. addk s 3 (λt. t))", { work: true });
    md(r`
> [!note] Church encodings are callbacks
> Lesson 7's "a thing is what you can do with it" is continuation passing. A Church boolean takes two continuations, what to do if it is true and what to do if it is false, and calls one. A pair, $\lambda s.\, s\ a\ b$, calls its callback with both parts. A list calls its callback once per element. None of them returns anything: each calls you back.
`);
    sec("In Lean");
    md(r`Lean's functions are curried too: ‹Nat → Nat → Nat› is ‹Nat → (Nat → Nat)›, and ‹addC 1› is a function.`);
    lean(r`def addC : Nat → Nat → Nat := fun x => fun y => x + y

#eval addC 1 2
#eval [1, 2, 3].map (addC 10)

def curry2 {α β γ : Type} (f : α × β → γ) : α → β → γ := fun a b => f (a, b)
def uncurry2 {α β γ : Type} (f : α → β → γ) : α × β → γ := fun p => f p.1 p.2

/-- Uncurrying and then currying gives the function back, by definition. -/
theorem curry_uncurry {α β γ : Type} (f : α → β → γ) : curry2 (uncurry2 f) = f := rfl`);
    lx(r`theorem compose2_apply {α β γ : Type} (f : β → γ) (g : α → β) (x : α) : compose2 f g x = f (g x) := by`, r`Define ‹compose2 f g›: the function that does ‹g›, then ‹f›. (Lean's own ‹∘› is ruled out.) The check, ‹rfl›, fails until your definition is written.`, r`  rfl`, [
      r`It takes ‹f› and ‹g› and returns a function: ‹fun x => …›.`,
      r`‹def compose2 {α β γ : Type} (f : β → γ) (g : α → β) : α → γ := fun x => f (g x)›`,
    ], { start: "  rfl", def: { start: "def compose2 {α β γ : Type} (f : β → γ) (g : α → β) : α → γ := sorry", solution: "def compose2 {α β γ : Type} (f : β → γ) (g : α → β) : α → γ := fun x => f (g x)", forbid: ["∘", "Function.comp"] } });
    lx(r`theorem map_map' (f g : Nat → Nat) (l : List Nat) : (l.map g).map f = l.map (compose2 f g) := by`, r`Mapping ‹g› and then ‹f› is mapping their composition once. Prove it by induction on the list.`, r`  induction l with
  | nil => rfl
  | cons h t ih => simp [List.map, compose2_apply, ih]`, [
      r`‹induction l with›: the empty list, then a head ‹h› on a tail ‹t›, with ‹ih› for the tail.`,
      r`In the second case, ‹simp [List.map, compose2_apply, ih]› unfolds one step of ‹map› on each side and uses the last exercise and ‹ih›.`,
    ]);
    sec("Exercises");
    md(r`Answer with a numeral or a boolean by name, or with the λ-term. The definitions above are in this notebook's session.`);
    ex("inc (inc 1)", r`Reduce $\mathsf{inc}\ (\mathsf{inc}\ 1)$, with $\mathsf{inc} = \mathsf{add}\ 1$.`, [r`Each $\mathsf{inc}$ adds one.`]);
    ex("compose double inc 2", r`Reduce $\mathsf{compose}\ \mathsf{double}\ \mathsf{inc}\ 2$. Which runs first?`, [r`$\mathsf{compose}\ f\ g\ x = f\ (g\ x)$: $g$ first.`]);
    ex("withThree (λn. addk n 4 (λt. t))", r`In continuation-passing style: reduce $\mathsf{withThree}\ (\lambda n.\, \mathsf{addk}\ n\ 4\ (\lambda t.\, t))$.`, [r`$\mathsf{withThree}$ calls its continuation with $3$; then $3 + 4$ is passed to $\lambda t.\, t$.`]);
    ex("map inc (cons 1 (cons 2 nil)) add 0", r`Add one to every element of $[1, 2]$, then sum: reduce $\mathsf{map}\ \mathsf{inc}\ (\mathsf{cons}\ 1\ (\mathsf{cons}\ 2\ \mathsf{nil}))\ \mathsf{add}\ 0$.`, [r`The list becomes $[2, 3]$, and its sum is $2 + 3$.`]);
    md(r`
> [!summary]
> JavaScript's arrow functions are λs. A curried function takes its arguments one at a time, so giving it some of them (partial application) makes a new function. Higher-order functions such as ‹map›, ‹compose› and ‹flip› are the λ-calculus's ordinary case. A callback, and continuation-passing style generally, hands a function "what to do next" instead of returning: Church encodings were callbacks all along.
`);
  });

  add("08-recursion.chalk", "Recursion and fixed points", "How a function can call itself without a name: self-application, the Y combinator derived from ω, factorial, and Z for call by value.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Recursion and fixed points");
    md(r`
> [!goal]
> Write a recursive function without naming it: find the trick that lets a function call itself, and the combinator that packages it.
`);
    md(r`The factorial is "if $n = 0$ then $1$ else $n \cdot \mathsf{fact}\ (n - 1)$". The definition mentions $\mathsf{fact}$, and a λ-term has no names to mention: ‹name := term› is shorthand, unfolded before reduction. How can a function refer to itself without a name?`);
    md(r`The factorial needs lesson 7's predecessor (each lesson starts with only the library):`);
    m("pred := λn. fst (n (λp. pair (snd p) (succ (snd p))) (pair 0 0))");
    md(r`
> [!mistake]
> The natural first try is to write the name anyway. Inside its own definition ‹fact› is not yet defined, so it is a free variable: $\mathsf{fact}\ 0$ works, because it never recurses, and $\mathsf{fact}\ 1$ gets stuck on the free ‹fact›.
`);
    m("fact := λn. if (iszero n) 1 (mul n (fact (pred n)))");
    m("fact 0");
    m("fact 1");
    sec("A term that copies itself");
    md(r`One term from lesson 4 does refer to itself, in a way: $\omega = \lambda x.\, x\ x$, applied to itself, hands itself its own copy.`);
    m("normal 2: omega omega", { work: true });
    md(r`That is the trick. A function cannot name itself, but it can be **given** itself, as an argument. Add a parameter $\mathit{self}$, write $\mathit{self}\ \mathit{self}$ where the function would call itself, and start it off as $\omega$ does, by applying it to itself:`);
    m("G := λself. λn. if (iszero n) 1 (mul n (self self (pred n)))");
    m("G G 3");
    md(r`$G\ G\ 3$ becomes "if $3 = 0$ then $1$ else $3 \cdot (G\ G\ (\mathsf{pred}\ 3))$": the copy of $G$ it was given is passed on, with a copy of itself.`);
    sec("Packaging the trick: Y");
    md(r`Writing $\mathit{self}\ \mathit{self}$ in every recursive function is a nuisance. We would rather write the honest step, $F = \lambda \mathit{self}.\, \lambda n.\, \ldots\ \mathit{self}\ (n - 1)$, and have something tie the knot. We want a term $X$ with $F\ X = X$: then $X$ is the factorial, since putting it in for $\mathit{self}$ gives it back. $X$ is a **fixed point** of $F$.`);
    md(r`
> [!try]
> $\omega\ \omega$ steps to itself. Slip an $F$ into $\omega$ so that each copy is passed through $F$: what does $(\lambda x.\, F\ (x\ x))\ (\lambda x.\, F\ (x\ x))$ step to?
`);
    md(r`It steps to $F\ ((\lambda x.\, F\ (x\ x))\ (\lambda x.\, F\ (x\ x)))$: $F$ applied to the term we started from. A fixed point of $F$. Abstract over $F$:`);
    md(r`
> [!definition] The Y combinator
> $Y = \lambda f.\, (\lambda x.\, f\ (x\ x))\ (\lambda x.\, f\ (x\ x))$ satisfies $Y\ g = g\ (Y\ g)$ for every $g$: $Y\ g$ is a fixed point of $g$. The equation is up to β: the two sides reduce to a common term, not one to the other.
`);
    m("normal 2: Y g", { step: 0 });
    md(r`The last line is also what $g\ (Y\ g)$ reduces to, in one step. Each unfolding hands $g$ another copy of the self-application, as many as it asks for.`);
    sec("Factorial");
    md(r`$Y\ F$ has no normal form (it unfolds for ever), so the engine keeps the definition as written; applied to a number, $F$'s test stops the unfolding. Defining ‹fact› again replaces the stuck one:`);
    m("fact := Y (λself. λn. if (iszero n) 1 (mul n (self (pred n))))");
    m("fact 2");
    m("fact 3", { work: true });
    md(r`That took 1030 β-steps, and $\mathsf{fact}\ 4$ takes 6732: numerals in unary, a predecessor that counts up from $0$ every time, and arguments copied unevaluated and computed again. The work shows the first steps and the last, and says how many it leaves out. This is why real languages build numbers in.`);
    sec("Under call by value");
    md(r`
> [!try]
> $Y\ g$ reduces to $g\ (A\ A)$ with $A = \lambda x.\, g\ (x\ x)$. Call by value evaluates an argument before the call. What happens to $A\ A$?
`);
    md(r`$A\ A$ steps to $g\ (A\ A)$, whose argument is $A\ A$ again: call by value never finishes evaluating $g$'s argument, so $g$ is never called.`);
    m("cbv 3: Y g", { work: true });
    md(r`The repair is to make the self-application a value, which waits until it is called: wrap it in a λ, $\lambda v.\, x\ x\ v$ (an η-expansion, lesson 4).`);
    md(r`
> [!definition] The Z combinator
> $Z = \lambda f.\, (\lambda x.\, f\ (\lambda v.\, x\ x\ v))\ (\lambda x.\, f\ (\lambda v.\, x\ x\ v))$. $Z\ g$ reduces to $g$ applied to a λ that wraps the self-application: a value, so call by value stops there, and the copy unfolds only when $g$ calls it.
`);
    m("Z := λf. (λx. f (λv. x x v)) (λx. f (λv. x x v))");
    m("cbv: Z g");
    md(r`
> [!theorem] Turing completeness
> With booleans, numerals, pairs and a fixed-point combinator, every computable function on the numbers can be written as a λ-term (Kleene; Turing showed λ-definable and Turing-computable coincide). Which terms have a normal form is then undecidable, which is why the engine reduces on a budget.
`);
    sec("In Lean");
    md(r`Lean has no Y: self-application has no type (λ-calculus II shows why), and a recursive Lean definition must be shown to terminate, as a recursion on a smaller number is. Yet the factorial is still a fixed point of its defining step.`);
    lean(r`def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

#eval fact 5

/-- The step that defines the factorial, with the recursive call abstracted. -/
def F (self : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * self n

theorem fact_fixed : ∀ n, F fact n = fact n := by
  intro n; cases n <;> rfl`);
    lx(`theorem fact_pos : ∀ n, 0 < fact n := by`, r`The factorial is never zero. Prove it by induction.`, `  intro n
  induction n with
  | zero => decide
  | succ k ih => simp [fact, ih]`, [r`‹induction n with›: ‹fact 0 = 1›, and ‹(k + 1) * fact k› is positive when ‹fact k› is.`, r`‹simp [fact, ih]› knows a product of positives is positive.`]);
    sec("Exercises");
    ex("normal 1: Y g", r`Take one step of $Y\ g$ in normal order. What is the term?`, [r`Put $g$ for $f$ in $Y$'s body.`]);
    ex("fact 1", r`Reduce $\mathsf{fact}\ 1$.`, [r`$1 \cdot \mathsf{fact}\ 0 = 1$.`]);
    ex("Y (λself. λn. if (iszero n) 0 (add n (self (pred n)))) 3", r`Change the factorial so that it sums instead: $0$ at $0$, and $n$ plus the sum up to $n - 1$ otherwise. Write it with $Y$ in a cell of your own. What does it give for $3$?`, [
      r`Replace ‹1› by ‹0› and ‹mul› by ‹add› in the step given to ‹Y›.`,
      r`$3 + 2 + 1 + 0$.`,
    ], { hide: true });
    md(r`
> [!summary]
> A function cannot name itself, but it can be given itself: self-application, as in $\omega$. $Y$ packages the trick: $Y\ g = g\ (Y\ g)$, a fixed point. Call by value needs $Z$, which delays the self-application. With fixed points the λ-calculus computes everything a computer can, and so whether a term stops is undecidable.

λ-calculus II adds types, and finds that they rule out $\omega$, $\Omega$ and $Y$: every simply typed term has a normal form.
`);
  });
}, { leanPrelude: true });

course("lambda-types", "λ-calculus II: types and proofs",
  "The simply typed λ-calculus: typing rules and derivation trees, type inference by unification, what types rule out, propositions as types, type safety, polymorphism and dependent types, with the theory proved in Lean.",
  "Logic and computation", (add, app) => {

  add("01-simple-types.chalk", "Simple types", "What goes wrong without types, what a type has to record to prevent it, and the three typing rules that follow.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Simple types");
    md(r`
> [!goal]
> Find what a label on a term has to say to rule out nonsense before anything runs, and type terms by the three rules that follow.
`);
    md(r`The untyped calculus refuses nothing. Hand $\mathsf{if}$ a numeral where it expects a boolean:`);
    m("if 2 a b");
    md(r`No complaint: $2$ is a function like everything else, so it takes $a$ and $b$ and gives $a\ (a\ b)$, which means nothing. Some terms never answer at all. $\Omega = (\lambda x.\, x\ x)\ (\lambda x.\, x\ x)$ steps to itself:`);
    m("normal 3: omega omega");
    md(r`It is back where it started after each step. The engine gives up after 10,000 steps; nothing in the term warned that it would never stop.`);
    md(r`
> [!try]
> Without running anything, what would you need to know about $f$ and $a$ to be sure that $f\ a$ makes sense?
`);
    sec("Types");
    md(r`Two things: that $f$ is a function, and that $a$ is the kind of thing $f$ expects. So label each term with what it is: data of some kind ($\mathsf{Nat}$, $\mathsf{Bool}$, or just $A$, $B$), or a function from one kind to another, written $A \to B$. Such a label is a **type**. A label must be checked, not trusted, so each binder states the type of what it binds: $\lambda x{:}A.\, M$ takes an $A$.`);
    md(r`
> [!definition] Simple types
> A **type** is a **base type** ($A$, $B$, $\mathsf{Nat}$, …) or an **arrow** $A \to B$, the type of functions from $A$ to $B$. The arrow groups to the right: $A \to B \to C$ is $A \to (B \to C)$, a function returning a function. A binder carries its type: $\lambda x{:}A.\, M$.
`);
    md(r`Type ‹->› for → and write the type after a colon: ‹type: \x:A. x›. The identity on $A$ takes an $A$ and gives it back:`);
    m("type: λx:A. x");
    sec("The rules");
    md(r`A term is built in one of three ways, and each way needs a rule saying what its type is.
- A **variable** has the type its binder gave it.
- A **function** $\lambda x{:}A.\, M$: assume $x : A$ and find the type $B$ of the body. The function turns $A$s into $B$s, so it has type $A \to B$.
- An **application** $M\ N$ answers the question above: $M$ must have an arrow type $A \to B$, and $N$ must have type $A$, exactly. Then $M\ N$ has type $B$.

Free names get their types from a **context**, written before ‹⊢› (or ‹|-›). With $\mathsf{Bool}$ and $\mathsf{Nat}$ kept apart, the nonsense from the start fails the third rule:`);
    m("type: if : Bool → A → A → A, two : Nat, a : A, b : A ⊢ if two a b");
    md(r`and the version that makes sense goes through:`);
    m("type: if : Bool → A → A → A, yes : Bool, a : A, b : A ⊢ if yes a b");
    md(r`
> [!mistake] Asking only for a function
> A looser application rule, "$M$ is some function", lets ‹if two a b› through: $\mathsf{if}$ is a function. The argument's type has to be the one the function expects, or the label says nothing. (Encoded as pure λ-terms, Church's $2$ and $\mathsf{if}$ are just functions, and the inference of lesson 3 accepts ‹if 2 a b›: it is base types such as $\mathsf{Nat}$ and $\mathsf{Bool}$ that tell numbers from booleans.)
`);
    md(r`
> [!definition] Typing rules
> A **context** $\Gamma$ lists the types of the variables in scope; a **judgment** $\Gamma \vdash M : T$ says $M$ has type $T$ there.
> - **Var**: if $x : T$ is in $\Gamma$, then $\Gamma \vdash x : T$.
> - **→I** (abstraction): if $\Gamma, x : A \vdash M : B$, then $\Gamma \vdash \lambda x{:}A.\, M : A \to B$.
> - **→E** (application): if $\Gamma \vdash M : A \to B$ and $\Gamma \vdash N : A$, then $\Gamma \vdash M\ N : B$.
`);
    sec("Derivations");
    md(r`Typing $\lambda f{:}A \to B.\, \lambda x{:}A.\, f\ x$ uses all three rules: Var for $f$ and for $x$, →E for $f\ x$, then →I for each binder. Stacked with each rule's premises above its conclusion, they form a tree, the **derivation**: axioms (Var) at the top, the judgment about the whole term at the bottom. ‹type:› draws it and lists its steps from the top down.`);
    md(r`
> [!try]
> Work out the type yourself, then step through the derivation.
`);
    m("type: λf:A→B. λx:A. f x", { step: 0 });
    sec("In Lean");
    md(r`The typing relation, as an inductive proposition with one constructor per rule; a derivation is a proof built from them.`);
    lean(r`/-- Simple types: base types and arrows. -/
inductive Ty where
  | base : String → Ty
  | arrow : Ty → Ty → Ty
  deriving Repr, DecidableEq

infixr:30 " ⇒ " => Ty.arrow

/-- Terms whose binders carry their types: λx:A. b. -/
inductive Tm where
  | var : String → Tm
  | lam : String → Ty → Tm → Tm
  | app : Tm → Tm → Tm
  deriving Repr, DecidableEq

/-- A context, innermost binding first. -/
abbrev Ctx := List (String × Ty)

/-- The typing relation, one constructor per rule. -/
inductive HasType : Ctx → Tm → Ty → Prop where
  | var {Γ x T} : Γ.lookup x = some T → HasType Γ (.var x) T
  | abs {Γ x A b B} : HasType ((x, A) :: Γ) b B → HasType Γ (.lam x A b) (A ⇒ B)
  | app {Γ f a A B} : HasType Γ f (A ⇒ B) → HasType Γ a A → HasType Γ (.app f a) B

def A : Ty := .base "A"
def B : Ty := .base "B"

/-- λx:A. x : A → A, as a derivation: →I over Var. -/
example : HasType [] (.lam "x" A (.var "x")) (A ⇒ A) := .abs (.var rfl)`);
    lx(`theorem K_typed : HasType [] (.lam "x" A (.lam "y" B (.var "x"))) (A ⇒ B ⇒ A) := by`, r`Build the derivation of $\vdash \lambda x{:}A.\, \lambda y{:}B.\, x : A \to B \to A$.`, `  exact .abs (.abs (.var rfl))`, [
      r`Two →I, then Var: ‹.abs (.abs (.var _))›.`,
      r`Var needs ‹x› to have type ‹A› in the context ‹[("y", B), ("x", A)]›; ‹rfl› computes the lookup.`,
    ]);
    sec("Exercises");
    md(r`Answer with a type, writing ‹->› for →: ‹(A -> B) -> A -> B›.`);
    ex("type: λx:A. λy:B. x", r`What type does $\lambda x{:}A.\, \lambda y{:}B.\, x$ have?`, [r`Two arguments, $A$ then $B$; it returns the first.`]);
    ex("type: λf:A→A. λx:A. f (f x)", r`What type does $\lambda f{:}A \to A.\, \lambda x{:}A.\, f\ (f\ x)$ have?`, [r`$f\ x : A$, so $f\ (f\ x) : A$ too.`]);
    ex("type: f : A → B ⊢ λx:A. f x", r`In the context $f : A \to B$, what type does $\lambda x{:}A.\, f\ x$ have?`, [r`The context's $f$ is not a binder of the term: only $x$ adds an arrow.`]);
    ex("type: λf:(A→B)→C. λg:A→B. f g", r`A function can take a function as its argument. What type does $\lambda f{:}(A \to B) \to C.\, \lambda g{:}A \to B.\, f\ g$ have?`, [r`$f\ g : C$. Put the binders' types in front, in parentheses where a type is itself an arrow.`]);
    md(r`
> [!summary]
> Untyped terms can compute nonsense, or never stop. A type labels a term as data of a base type or as a function $A \to B$, and binders state their types. Three rules, one per way of building a term, give a term its type: Var reads the context, →I types a function by its body, →E types an application when the argument has exactly the type the function expects. A derivation is the tree of rules used.
`);
    md(r`$\Omega$ is built from $\lambda x.\, x\ x$. What type could that $x$ have? The next lesson tries, and reads what the checker says when a term has no type.`);
  });

  add("02-derivations.chalk", "Typing derivations", "Why Ω's half has no type, where a derivation gets stuck, shadowing, one type per term, and the checker proved sound.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Typing derivations");
    md(r`
> [!goal]
> Say exactly where a term with no type gets stuck, read derivations in a context, and see why a term has only one type.
`);
    md(r`$\Omega$'s half, $\lambda x.\, x\ x$, applies $x$ to $x$, so $x$ must be a function. Try to give it a type.`);
    md(r`
> [!try]
> What goes wrong with $x : A$? With $x : A \to A$? Predict each message.
`);
    m("type: λx:A. x x");
    m("type: λx:A→A. x x");
    md(r`A base type cannot be applied. An arrow can, but $x : A \to A$ wants an $A$ and is handed itself. Whatever type $T$ you pick, $x\ x$ needs $T = T \to B$ for some $B$: $T$ would be a proper part of itself, and no type is. So $\lambda x.\, x\ x$ has no type, and $\Omega$ has none either. Lesson 4 returns to what that buys.`);
    sec("Reading a derivation");
    md(r`A derivation is a certificate: each step can be checked on its own, against its premises. The checker builds it bottom-up: to type $\lambda x{:}A.\, M$ it adds $x : A$ to the context and types $M$; to type $M\ N$ it types both and checks that they fit. The tree is read the other way, from the axioms down. Long contexts are named $\Gamma_1, \Gamma_2, \ldots$ under the tree.`);
    m("type: λf:A→B. λg:B→C. λx:A. g (f x)", { work: true });
    sec("Where a derivation gets stuck");
    md(r`Each rule has a condition, and a term without a type is one where some condition fails: Var, when a name has no type; →E, when the function is not a function (as with $x\ x$ at $x : A$), or when its argument has the wrong type.`);
    md(r`
> [!try]
> Which condition fails in each of these?
`);
    m("type: λf:A→B. λx:B. f x");
    m("type: λx:A. y");
    sec("Shadowing");
    md(r`
> [!mistake] The outer x
> A natural guess for $\lambda x{:}A.\, \lambda x{:}B.\, x$ is $A \to B \to A$, reading the last $x$ as the first binder's. But the inner binder hides the outer one: the context remembers only the nearest $x$.
`);
    m("type: λx:A. λx:B. x");
    md(r`It has to be so, or the type would disagree with what the term does: given two arguments, it returns the second.`);
    m("normal: (λx. λx. x) a b");
    sec("One type");
    md(r`At no node of a derivation is there a choice: the term's shape picks the rule, and the binder's type extends the context. So a term has at most one type in a context; the Lean below proves it. Take the binder's type away and the choice is back: $\lambda x.\, x$ could be $A \to A$, or $B \to B$, or $(A \to B) \to A \to B$, and the checker will not guess:`);
    m("type: λx. x");
    sec("In Lean");
    md(r`The checker, as a function, and the proof that it is right: whatever type it returns, the term has that type by the rules. The engine's ‹type:› is the same checker, with the same theorem (‹check_sound›), which is why its steps are marked verified.`);
    lean(r`/-- The checker: the type, if the term has one. -/
def typeOf (Γ : Ctx) : Tm → Option Ty
  | .var x => Γ.lookup x
  | .lam x A b => (typeOf ((x, A) :: Γ) b).map (A ⇒ ·)
  | .app f a =>
    match typeOf Γ f, typeOf Γ a with
    | some (.arrow A B), some A' => if A = A' then some B else none
    | _, _ => none

#eval typeOf [] (.lam "x" A (.var "x"))
#eval typeOf [] (.lam "x" A (.app (.var "x") (.var "x")))

/-- What the checker says is so. -/
theorem typeOf_sound : ∀ (t : Tm) (Γ : Ctx) (T : Ty), typeOf Γ t = some T → HasType Γ t T := by
  intro t
  induction t with
  | var x => intro Γ T h; exact .var h
  | lam x A b ih =>
    intro Γ T h
    simp only [typeOf, Option.map_eq_some_iff] at h
    obtain ⟨B, hb, rfl⟩ := h
    exact .abs (ih _ _ hb)
  | app f a ihf iha =>
    intro Γ T h
    simp only [typeOf] at h
    split at h
    · rename_i A B A' hf ha
      split at h
      · rename_i hA; subst hA; cases h; exact .app (ihf _ _ hf) (iha _ _ ha)
      · cases h
    · cases h`);
    lx(`theorem HasType.unique {Γ : Ctx} {t : Tm} {T U : Ty} (h₁ : HasType Γ t T) (h₂ : HasType Γ t U) : T = U := by`, r`A term has at most one type in a context. Prove it by induction on the first derivation.`, `  induction h₁ generalizing U with
  | var h => cases h₂ with | var h' => rw [h] at h'; exact Option.some.inj h'
  | abs _ ih => cases h₂ with | abs h' => rw [ih h']
  | app _ _ ihf _ => cases h₂ with | app hf' _ => cases ihf hf'; rfl`, [
      r`‹induction h₁ generalizing U with›, and in each case ‹cases h₂›: the second derivation must end with the same rule.`,
      r`Var: both lookups give ‹some _›, so the types are equal (‹Option.some.inj›). →I: the bodies' types agree by the hypothesis. →E: the functions' types ‹A ⇒ T› and ‹A' ⇒ U› agree, so ‹T = U›.`,
    ]);
    sec("Exercises");
    ex("type: f : A → B, g : B → C ⊢ λx:A. g (f x)", r`In the context $f : A \to B,\ g : B \to C$, what type does $\lambda x{:}A.\, g\ (f\ x)$ have?`, [r`$f\ x : B$, then $g$ takes it to $C$.`]);
    ex("type: λx:A→B→C. λy:A→B. λz:A. x z (y z)", r`What type does $\lambda x{:}A \to B \to C.\, \lambda y{:}A \to B.\, \lambda z{:}A.\, x\ z\ (y\ z)$ have? (It is $S$.)`, [r`The body has type $C$; put the three binders' types in front.`]);
    ex("type: y : A ⊢ λx:A→B. x y", r`In the context $y : A$, the term $\lambda x{:}T.\, x\ y$ should give back a $B$. Choose $T$, and give the type of the whole term.`, [r`$x$ is applied to $y : A$ and must return a $B$.`, r`So $T = A \to B$, and the term has type $T \to B$.`], { hide: true });
    md(r`
> [!summary]
> A derivation is a certificate, checked rule by rule. A term has no type when a rule's condition fails: a variable with no type, a non-function applied, an argument of the wrong type; $\lambda x.\, x\ x$ fails for every choice of type. An inner binder hides an outer one. The checker is sound, and a term has at most one type in a context.
`);
    md(r`Every binder so far carried its type, and without them the checker refuses. Must every type be written, or can it be worked out from how a term uses its variables?`);
  });

  add("03-inference.chalk", "Type inference", "Types without annotations: unknown types as variables, the equations a term imposes, unification and the occurs check.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Type inference");
    md(r`
> [!goal]
> Find the most general type of a term whose binders have no types, by solving the equations its applications impose.
`);
    md(r`Without a type on its binder, $\lambda x.\, x$ has the type $A \to A$, and $B \to B$, and $(A \to B) \to A \to B$: no single answer, until we ask for the best one.`);
    md(r`
> [!try]
> Find a type for $\lambda f.\, \lambda x.\, f\ x$ by hand. What were you forced to decide, and what could you leave open?
`);
    sec("Unknowns and equations");
    md(r`Treat the unknown types like unknowns in algebra. Say $f : \tau_1$ and $x : \tau_2$, and call the type of $f\ x$ $\tau_3$. Only the application forces anything: $f\ x$ types when $f$ is a function from $x$'s type to the result's, $\tau_1 = \tau_2 \to \tau_3$. Put that in, and the term has type $(\tau_2 \to \tau_3) \to \tau_2 \to \tau_3$. Nothing constrains $\tau_2$ and $\tau_3$, so they stay variables, $\alpha$ and $\beta$:`);
    m("infer: λf. λx. f x", { work: true });
    md(r`Equations can meet. In $\lambda f.\, \lambda x.\, f\ (f\ x)$, $f$ is applied twice, and each application gives an equation for $f$'s type.`);
    md(r`
> [!try]
> Predict the type: what does applying $f$ to its own result force?
`);
    m("infer: λf. λx. f (f x)", { step: 0 });
    md(r`Two arrows are equal only when their arguments are equal and their results are, so $\tau_2 \to \tau_3 = \tau_3 \to \tau_4$ splits into $\tau_2 = \tau_3$ and $\tau_3 = \tau_4$: $f$ must return the type it takes. The answer, $(\alpha \to \alpha) \to \alpha \to \alpha$, is the type of the Church numeral $2$.`);
    md(r`
> [!definition] Inference
> 1. Give each binder without a type, and each application's result, a **type variable** $\tau_1, \tau_2, \ldots$.
> 2. Each application $M\ N$ gives an equation: $M$'s type $= N$'s type $\to$ the result's.
> 3. Solve the equations one at a time (**unification**): an equation $\tau = T$ puts $T$ for $\tau$ everywhere; two arrows are equal when their arguments and their results are.
> 4. The variables left are named $\alpha, \beta, \ldots$: any types put for them give a type of the term.
`);
    md(r`$S$, three binders and three applications, goes the same way:`);
    m("infer: S");
    sec("The most general type");
    md(r`The variables left over are a promise: any types put for them give a type of the term. $K$ comes out as $\alpha \to \beta \to \alpha$,`);
    m("infer: K");
    md(r`so $A \to B \to A$ and $(A \to A) \to B \to A \to A$ are types of $K$ too: instances of it. Unification never commits to more than the equations force, so the type it finds is the **principal type**: every type of the term is an instance of it (Hindley, 1969). One answer covers them all.`);
    sec("The occurs check");
    md(r`Lesson 2 showed that $\lambda x.\, x\ x$ has no type by trying guesses. Inference finds it in one equation: $x : \tau_1$ applied to itself gives $\tau_1 = \tau_1 \to \tau_2$.`);
    m("infer: λx. x x");
    md(r`
> [!mistake] Just substitute
> Putting $\tau_1 \to \tau_2$ for $\tau_1$ never ends: $\tau_1 = (\tau_1 \to \tau_2) \to \tau_2 = ((\tau_1 \to \tau_2) \to \tau_2) \to \tau_2 = \cdots$. A variable cannot be solved by a type that contains it, so unification checks for that (the **occurs check**) and gives up. Allowing the infinite type instead would give $\Omega$ a type.
`);
    sec("Some types given");
    md(r`Types given and types found mix: annotated binders keep their types, and the rest is inferred around them. A free variable gets a type variable too, and the answer says what it had to be.`);
    m("infer: λf:A→B. λx. f x");
    m("infer: f x");
    md(r`Every inferred type is checked: the term, annotated with it, goes through the type checker of lesson 1, and the tree shown is that check.`);
    sec("In Lean");
    md(r`Lean infers too, by the same kind of unification: give it some types and it finds the rest.`);
    lean(r`#check fun (f : Nat → Bool) x => f x
#check fun (x : Nat) (_ : String) => x`);
    lx(`theorem typing_by_inference : ∃ T, HasType [] (.lam "f" (A ⇒ B) (.lam "x" A (.app (.var "f") (.var "x")))) T := by`, r`Show that $\lambda f{:}A \to B.\, \lambda x{:}A.\, f\ x$ has a type, without writing it: let Lean infer it from the derivation.`, `  exact ⟨_, .abs (.abs (.app (.var rfl) (.var rfl)))⟩`, [
      r`‹exact ⟨_, derivation⟩›: the underscore is solved by unification with the derivation's conclusion.`,
      r`The derivation is →I, →I, then →E over two Vars.`,
    ]);
    sec("Exercises");
    md(r`Answer with letters for the type variables, like ‹a -> b -> a›; any names will do, as long as the shape matches.`);
    ex("infer: λx. λy. y", r`Infer the type of $\lambda x.\, \lambda y.\, y$.`, [r`Two arguments of unrelated types; it returns the second.`]);
    ex("infer: λf. λg. λx. g (f x)", r`Infer the type of composition, $\lambda f.\, \lambda g.\, \lambda x.\, g\ (f\ x)$.`, [r`$x : \alpha$, $f : \alpha \to \beta$, $g : \beta \to \gamma$.`]);
    ex("infer: λx. λf. f x", r`Infer the type of $\lambda x.\, \lambda f.\, f\ x$.`, [r`$f$ is applied to $x$.`]);
    ex("infer: λx. λy. x (y x)", r`Infer the type of $\lambda x.\, \lambda y.\, x\ (y\ x)$, by writing its two equations and solving them.`, [r`Say $x : \tau_1$, $y : \tau_2$. Then $y\ x$ gives $\tau_2 = \tau_1 \to \tau_3$, and $x\ (y\ x)$ gives $\tau_1 = \tau_3 \to \tau_4$.`, r`Put the second into the first: $y : (\tau_3 \to \tau_4) \to \tau_3$.`]);
    md(r`
> [!summary]
> Inference gives each unknown type a variable, turns each application into an equation, and solves the equations by unification. The occurs check rejects a type that would contain itself. The answer is the principal type: every other type of the term is an instance of it.
`);
    md(r`$\lambda x.\, x\ x$ has no simple type, so neither do $\Omega$ and $Y$, the terms that loop. Are they the only terms types rule out, and can a typed term ever run for ever?`);
  });

  add("04-normalization.chalk", "What types rule out", "Ω and Y fail to type, every typed term stops, and what that costs.", ({ sec, md, m, ex, lean, lx }) => {
    sec("What types rule out");
    md(r`
> [!goal]
> See $\Omega$ and $Y$ fail to type, see why every typed term reaches a normal form, and what that guarantee costs.
`);
    md(r`Lesson 1 opened with $\Omega$ looping. $Y$, which gives the untyped calculus its recursion, unfolds for as long as you let it:`);
    m("normal 4: Y f");
    md(r`
> [!try]
> Both are built on self-application. What will inference say about each?
`);
    m("infer: omega");
    m("infer: Y");
    md(r`The occurs check both times: inside $Y$, $\lambda x.\, f\ (x\ x)$ has the same $x\ x$.`);
    sec("Every typed term stops");
    md(r`Is that luck, or can no typed term loop? Watch what a β-step does to types. A redex $(\lambda x{:}A.\, M)\ N$ uses up a function of type $A \to B$. A redex the step creates is headed by a function of type $A$ or $B$: smaller than $A \to B$. New work appears only at smaller types, and types cannot shrink for ever. That is not yet a proof, since a step can also copy redexes already inside $N$; Tait's method turns the idea into one.`);
    md(r`
> [!theorem] Strong normalization
> In the simply typed λ-calculus every reduction sequence of a typed term is finite: every typed term has a normal form, and every strategy reaches it (Tait, 1967).
`);
    md(r`So a typed term never loops. It can still take a long time: the theorem says reduction ends, not that it ends soon, and a short typed term can have an enormous normal form.`);
    sec("The price");
    md(r`Every typed term stops, so no fixed-point combinator has a type, and the simply typed calculus has no unbounded recursion: it is not Turing complete. Typed languages add recursion back as a primitive (‹fix›, ‹let rec›), and give up termination with it.`);
    md(r`Types also refuse some terms that would run fine. Give the identity to a function that uses its argument on an $a$ and on a $b$:`);
    m("normal: (λf. pair (f a) (f b)) (λx. x)");
    m("infer: a : A, b : B ⊢ (λf. pair (f a) (f b)) (λx. x)");
    md(r`It reduces to the pair of $a$ and $b$, but a simply typed $f$ has one type, and the identity is needed at $A \to A$ and at $B \to B$. An identity written once for every type is lesson 7's polymorphism.`);
    sec("Typed numerals");
    md(r`Much of Church's arithmetic survives. A numeral has type $(\alpha \to \alpha) \to \alpha \to \alpha$, and multiplication is typed:`);
    m("infer: 3");
    m("infer: mul");
    md(r`‹mul›'s principal type is more general than numerals need: put $A \to A$ for each of $\alpha, \beta, \gamma$ and it becomes $N \to N \to N$, where $N = (A \to A) \to A \to A$ is the type of numerals at $A$.`);
    md(r`Not all of it survives. Church's $\mathsf{and} = \lambda p.\, \lambda q.\, p\ q\ p$ passes $p$ to itself:`);
    m("infer: and");
    md(r`
> [!try]
> When $p$ is false, $p\ q\ p$ returns $p$, which is false. So what could stand in place of the last $p$? Predict whether the result has a type.
`);
    m("infer: λp. λq. p q false");
    md(r`The same truth table, no self-application, and a type.`);
    sec("In Lean");
    md(r`A small typed language: numbers, booleans, addition, a test for zero and ‹if›. Its evaluator is structurally recursive, so Lean accepts it as total: it always stops. With no functions in the language, termination is that easy; for λ-terms it is the theorem above. A program can still be stuck: ‹1 + true› has no value, and the type checker refuses it before it runs.`);
    lean(r`inductive Expr where
  | num : Nat → Expr
  | tt : Expr
  | ff : Expr
  | add : Expr → Expr → Expr
  | isZero : Expr → Expr
  | ite : Expr → Expr → Expr → Expr

inductive T where
  | nat | bool
  deriving DecidableEq, Repr

def typeOfE : Expr → Option T
  | .num _ => some .nat
  | .tt | .ff => some .bool
  | .add a b => match typeOfE a, typeOfE b with
    | some .nat, some .nat => some .nat
    | _, _ => none
  | .isZero a => match typeOfE a with
    | some .nat => some .bool
    | _ => none
  | .ite c t e => match typeOfE c, typeOfE t, typeOfE e with
    | some .bool, some A, some B => if A = B then some A else none
    | _, _, _ => none

inductive Val where
  | num : Nat → Val
  | bool : Bool → Val
  deriving DecidableEq, Repr

/-- Evaluation; none is a program stuck on a type error. -/
def evalE : Expr → Option Val
  | .num n => some (.num n)
  | .tt => some (.bool true)
  | .ff => some (.bool false)
  | .add a b => match evalE a, evalE b with
    | some (.num m), some (.num n) => some (.num (m + n))
    | _, _ => none
  | .isZero a => match evalE a with
    | some (.num n) => some (.bool (n == 0))
    | _ => none
  | .ite c t e => match evalE c with
    | some (.bool true) => evalE t
    | some (.bool false) => evalE e
    | _ => none

#eval evalE (.ite (.isZero (.num 0)) (.num 1) (.num 2))
#eval evalE (.add (.num 1) .tt)`);
    lx(`theorem rejects : typeOfE (.add (.num 1) .tt) = none := by`, r`The type checker refuses ‹1 + true›, the program that gets stuck.`, `  rfl`, [r`Both sides compute: ‹rfl›.`]);
    sec("Exercises");
    ex("infer: λx. λy. x y y", r`Infer the type of $\lambda x.\, \lambda y.\, x\ y\ y$.`, [r`$x$ takes $y$ twice.`]);
    ex("infer: λf. f (λx. x)", r`Infer the type of $\lambda f.\, f\ (\lambda x.\, x)$.`, [r`$f$ is given the identity, of type $\alpha \to \alpha$.`]);
    ex("infer: λp. λq. p true q", r`Church's $\mathsf{or} = \lambda p.\, \lambda q.\, p\ p\ q$ passes $p$ to itself too, and has no simple type. When $p$ is true, the $p$ it passes is true. Repair it the same way as ‹and›, and infer the type of the result.`, [r`Replace the middle $p$ by $\mathsf{true}$: $\lambda p.\, \lambda q.\, p\ \mathsf{true}\ q$.`, r`$\mathsf{true} : \alpha \to \beta \to \alpha$, and $p$ takes it and then $q$.`], { hide: true });
    md(r`
> [!summary]
> Self-application has no simple type, so neither $\Omega$ nor $Y$ does. Every typed term reaches a normal form (strong normalization): a β-step makes new work only at smaller types. The price: no unbounded recursion, and some harmless terms refused, since a simply typed function uses its argument at one type.
`);
    md(r`Look again at the arrow rules. From $B$, assuming $A$, conclude $A \to B$; from $A \to B$ and $A$, conclude $B$. Read $\to$ as "implies", and these are the rules for implication in logic. The next lesson asks whether that is a coincidence.`);
  });

  add("05-curry-howard.chalk", "Propositions as types", "The typing rules turn out to be the rules of logic: a type is a proposition, a term a proof of it, β-reduction simplifies proofs, and Peirce's law, true by truth table, has no term.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Propositions as types");
    md(r`
> [!goal]
> Read a type as a proposition and a term as its proof, prove implications by writing functions, and find a tautology that no function proves.
`);
    md(r`Lesson 4 ended on a resemblance: read $\to$ as "implies", and the arrow rules look like the rules for implication. Test it on the types already found.`);
    md(r`
> [!try]
> $K = \lambda x.\, \lambda y.\, x$ has type $A \to B \to A$. Read $A$ and $B$ as statements and $\to$ as "implies": is it true whatever $A$ and $B$ are?
`);
    m("taut(p → q → p)");
    md(r`A tautology. So is $S$'s type, $(A \to B \to C) \to (A \to B) \to A \to C$:`);
    m("taut((p → q → r) → (p → q) → p → r)");
    md(r`
> [!try]
> Is every type a tautology? Look for a closed term of type $A \to B$, and ask the truth table about $p \to q$.
`);
    m("taut(p → q)");
    md(r`Not a tautology, and no term either. A function of type $A \to B$ has to produce a $B$, and inside $\lambda x{:}A.\, \ldots$ the only thing at hand is $x : A$. Anything else is a variable with no type:`);
    m("type: λx:A. y");
    sec("Proofs as programs");
    md(r`Put the typing rules next to natural deduction's rules for implication, and look only at the types:
- **Var**: $x : A$ in the context gives $A$. In logic: use an assumption.
- **→I**: if $M : B$ with $x : A$ added, then $\lambda x{:}A.\, M : A \to B$. In logic: assume $A$, prove $B$, and conclude $A \to B$, discharging the assumption.
- **→E**: $M : A \to B$ and $N : A$ give $M\ N : B$. In logic: modus ponens.

They are the same rules. A term records which rule was used where, so a term is a proof, written compactly, and its type is what it proves.`);
    md(r`
> [!theorem] Curry–Howard
> Read base types as propositions and $A \to B$ as "$A$ implies $B$". A closed term of type $T$ is a proof of $T$ in intuitionistic propositional logic (its part with only $\to$), and every such proof is a term: Var is using an assumption, →I is proving an implication by assuming its premise, →E is modus ponens. (Curry saw it for combinators in the 1930s, Howard for λ-terms in 1969.)
`);
    md(r`A derivation tree is then a proof tree. Here is composition's; read only the types, and it proves that implication is transitive: from $A \to B$ and $B \to C$, conclude $A \to C$.`);
    m("type: λf:A→B. λg:B→C. λx:A. g (f x)", { work: true });
    md(r`Curry's version: the types of $K$ and $S$ are exactly the two axioms of Hilbert's logic of implication, and application is modus ponens, its one rule.`);
    sec("Simplifying a proof");
    md(r`What does β-reduction do to a proof? A redex $(\lambda x{:}A.\, M)\ N$ proves $A \to B$ by →I only to use it at once by →E: a detour. The step puts the proof $N$ of $A$ wherever $M$ used the assumption $x$, and leaves a direct proof of the same conclusion.`);
    m("type: a : A ⊢ (λx:A. λy:B. x) a");
    m("normal: (λx:A. λy:B. x) a");
    md(r`Both prove $B \to A$ from $a : A$; the second (printed without its binder's type) with no detour. Read as logic, lesson 4's theorem says that every proof simplifies to one with no detours (Prawitz, 1965). That gives a short proof that the logic is consistent. A closed term with no redex is a λ (anything else has a variable at its head, and a closed term has no free one), so its type is an arrow. A base type $A$ has no closed term in normal form, hence none at all: not everything is provable.`);
    sec("A tautology with no proof");
    md(r`Each rule keeps truth, row by row of a truth table, so every type with a term is a tautology. The converse is the real question. Take **Peirce's law**, $((A \to B) \to A) \to A$:`);
    m("taut(((p → q) → p) → p)");
    md(r`
> [!try]
> Find a term of type $((A \to B) \to A) \to A$.
`);
    md(r`Given $h : (A \to B) \to A$, the only way to an $A$ is through $h$, and $h$ wants a function from $A$ to $B$. The obvious one to hand it returns what it is given:`);
    m("type: λh:(A→B)→A. h (λa:A. a)");
    md(r`That turns an $A$ into an $A$, not a $B$, and nothing in sight makes a $B$. No term does better: every term has a normal form, so it is enough to search the normal ones, and a short search finds none of this type. Peirce's law is true by truth table and has no proof here.`);
    md(r`The truth table assumes that $A$ is true or false, one or the other, even when nobody can say which. A proof that is a program has to actually produce its $A$. Logic that asks for that is **intuitionistic**, and the simply typed terms prove exactly its implications. Classical logic adds the excluded middle, $A \lor \lnot A$, which no program proves: in the Lean below it comes from Lean's axiom of choice.`);
    sec("Negation");
    md(r`Simple types have only arrows, but negation fits. Let $F$ be a proposition with no proof, falsity, and read $\lnot A$ as $A \to F$: a way of turning a proof of $A$ into the impossible. (Lean defines ‹¬P› as ‹P → False›.) Then $A \to \lnot\lnot A$ is $A \to (A \to F) \to F$, and has a term:`);
    m("type: λa:A. λk:A→F. k a");
    md(r`The converse, $\lnot\lnot A \to A$, is again a tautology with no term: a $k : (A \to F) \to F$ only ever gives an $F$.`);
    sec("In Lean");
    md(r`In Lean propositions are types and proofs are terms, literally: a tactic proof builds a term, and ‹fun› writes one directly. ‹P ∧ Q› is a type of pairs, and a proof of ‹P ∨ Q› is one of the two, tagged with which.`);
    lean(r`theorem K_prop (P Q : Prop) : P → Q → P := fun p _ => p
theorem S_prop (P Q R : Prop) : (P → Q → R) → (P → Q) → P → R := fun f g p => f p (g p)

/-- Peirce's law needs the excluded middle. -/
theorem peirce (P Q : Prop) : ((P → Q) → P) → P := by
  intro h
  cases Classical.em P with
  | inl p => exact p
  | inr np => exact h (fun p => absurd p np)`);
    lx(`theorem imp_trans (P Q R : Prop) : (P → Q) → (Q → R) → P → R := by`, r`Prove that implication is transitive. The proof is the composition function.`, `  intro f g p
  exact g (f p)`, [r`‹intro f g p› names the assumptions.`, r`Apply ‹f› to ‹p›, then ‹g› to that.`]);
    lx(`theorem and_swap (P Q : Prop) : P ∧ Q → Q ∧ P := by`, r`Prove that ∧ commutes. A proof of ‹P ∧ Q› is a pair.`, `  intro ⟨p, q⟩
  exact ⟨q, p⟩`, [r`‹intro ⟨p, q⟩› takes the pair apart.`, r`Build the swapped pair with ‹⟨q, p⟩›.`]);
    sec("Exercises");
    ex("type: λf:A→B→C. λb:B. λa:A. f a b", r`What does $\lambda f{:}A \to B \to C.\, \lambda b{:}B.\, \lambda a{:}A.\, f\ a\ b$ prove? Give its type.`, [r`It swaps the order of two assumptions.`]);
    ex("infer: λf. λk. λa. k (f a)", r`Prove contraposition, $(A \to B) \to \lnot B \to \lnot A$, that is $(A \to B) \to (B \to F) \to A \to F$: write a term without types, in a cell of your own, taking its three arguments in that order, and give the type ‹infer:› finds for it.`, [
      r`Given $a : A$, $f$ makes a $B$, and $k$ turns a $B$ into $F$.`,
      r`It is composition again: $\lambda f.\, \lambda k.\, \lambda a.\, k\ (f\ a)$.`,
    ], { hide: true });
    ex("taut(¬¬p → p)", r`Is $\lnot\lnot A \to A$ a tautology? Answer ‹⊤› or ‹⊥›.`, []);
    md(r`
> [!note] Application: illegal states
> A product is $\land$ and a sum is $\lor$, in programs too. [Make illegal states unrepresentable](#course=lambda-types&lesson=5&app=1), an optional notebook beside this lesson, replaces a record of flags that allows nonsense states with a tagged union that does not.
`);
    md(r`
> [!summary]
> The typing rules are natural deduction's rules for implication: a type is a proposition and a closed term a proof of it; Var is an assumption, →I assuming, →E modus ponens, and a β-step removes a detour from a proof. Every type with a term is a tautology, but not every tautology has a term: Peirce's law and $\lnot\lnot A \to A$ need classical logic's excluded middle, which no program proves.
`);
    md(r`A proof is a program, and lesson 1 promised that a typed program cannot compute nonsense. What exactly does a type promise about a program while it runs?`);
  });

  app("05a-illegal-states.chalk", "Make illegal states unrepresentable", "A record of flags whose type allows states that mean nothing, and a tagged union whose every value means something: counting a type's values, sums and products as ∨ and ∧, and a function's type as a promise to handle every case.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Make illegal states unrepresentable");
    md(r`
> [!goal]
> Count the values of a type, spot the values that mean nothing, and replace the type with one whose every value means something, so that the type checker rules the nonsense out.
`);
    md(r`An application of lesson 5, outside the course's order: nothing later depends on it. It reads a product as $\land$ and a sum as $\lor$, as lesson 5's Lean does, uses ‹type:› from lessons 1 and 2, and some Lean. The code is TypeScript; you need only read it.`);
    sec("A type with too many values");
    md(r`A screen fetches some data. Written with flags, its state is:

‹‹‹ts
type Fetch = {
  loading: boolean;
  error?: string;     // present when the fetch failed
  data?: Item[];      // present when it succeeded
};
‹‹‹

Four states mean something: nothing asked yet, loading, failed with a message, loaded with data. But the type also allows ‹{ loading: true, error: "timeout", data: [] }›: loading, failed and loaded at once. Nothing stops code from building it, so every reader of the state has to guess, and the order of its ‹if›s decides what the screen shows.`.replace(/‹‹‹/g, "```"));
    md(r`Forget the message and the items for a moment, and count: with $l$ for loading, $e$ for an error being there and $d$ for data being there, three yes-or-no fields allow $2 \cdot 2 \cdot 2$ combinations:`);
    m("2^3");
    md(r`The meaningful ones have at most one of the three. Their truth table has 4 true rows of 8, and ‹sat› finds a state that is loading and failed at once:`);
    m("truthtable((¬l ∧ ¬e ∧ ¬d) ∨ (l ∧ ¬e ∧ ¬d) ∨ (¬l ∧ e ∧ ¬d) ∨ (¬l ∧ ¬e ∧ d))");
    m("sat(l ∧ e)");
    sec("A tagged union");
    md(r`Say instead which state it is, and give each state only the fields it has:

‹‹‹ts
type Fetch =
  | { tag: "idle" }
  | { tag: "loading" }
  | { tag: "failed"; error: string }
  | { tag: "loaded"; data: Item[] };
‹‹‹

Every value of this type is one of the four states. A loading state with an error is not a value of the type at all: the compiler refuses to build it, before the program runs. And code that reads the state can ask the compiler to check that it handles every tag:

‹‹‹ts
function message(s: Fetch): string {
  switch (s.tag) {
    case "idle":    return "Nothing yet";
    case "loading": return "Loading…";
    case "failed":  return "Failed: " + s.error;   // s.error exists here, and only here
    case "loaded":  return s.data.length + " items";
  }
}
‹‹‹`.replace(/‹‹‹/g, "```"));
    sec("Products, sums and counting");
    md(r`
> [!definition] Products and sums
> A record of an $A$ and a $B$ is a **product**, $A \times B$: one of each, so $|A| \cdot |B|$ values. A tagged union of $A$ and $B$ is a **sum**, $A + B$: one or the other, tagged with which, so $|A| + |B|$ values. A function from $A$ to $B$ picks a $B$ for each $A$: $|B|^{|A|}$ of them.
`);
    md(r`The flags type is a product of three two-valued fields, $2 \cdot 2 \cdot 2 = 8$; the union is a sum of four one-valued cases, $1 + 1 + 1 + 1 = 4$ (leaving out the message and the items, as before). Lesson 5 reads the same types as propositions: a pair holds a proof of each part, so a product is $\land$; a sum holds one of them, saying which, so it is $\lor$. The flags type says "loading, and maybe an error, and maybe data"; the union says "idle, or loading, or failed, or loaded", exactly one.`);
    sec("A sum as what you can do with it");
    md(r`Simple types have only arrows, but lesson I.7's trick gives sums anyway: a thing is what you can do with it. What do you do with "data or an error"? Handle it: given what to do with data, $k : D \to R$, and what to do with an error, $h : E \to R$, produce an $R$. So the sum is the type $(D \to R) \to (E \to R) \to R$, and "it succeeded with $d$" is the term that calls the first handler:`);
    m("type: λd:D. λk:D→R. λh:E→R. k d");
    md(r`A function's type is a promise it keeps. To get an $R$ out of a result $r$, you must hand it both handlers:`);
    m("type: show : D → R, fail : E → R, r : (D→R)→(E→R)→R ⊢ r show fail");
    md(r`Hand it only the data handler, and what you get is not an $R$ but a function still waiting for the error handler: the type will not let you forget the error case.`);
    m("type: show : D → R, r : (D→R)→(E→R)→R ⊢ r show");
    sec("In Lean");
    md(r`In Lean a product is a ‹structure› and a sum an ‹inductive› type with several constructors. The structure builds the nonsense state without complaint:`);
    lean(r`structure FetchFlags where
  loading : Bool
  error : Option String
  data : Option (List Nat)

def nonsense : FetchFlags := { loading := true, error := some "timeout", data := some [1, 2] }`);
    md(r`The inductive type has one constructor per state, and each takes only what its state has:`);
    lean(r`inductive Fetch where
  | idle
  | loading
  | failed (error : String)
  | loaded (data : List Nat)

def Fetch.isLoading : Fetch → Bool
  | .loading => true
  | _ => false

def Fetch.error? : Fetch → Option String
  | .failed e => some e
  | _ => none

/-- No state is loading and failed at once: checked for every state, case by case. -/
theorem not_loading_and_failed (s : Fetch) : ¬ (s.isLoading = true ∧ s.error?.isSome = true) := by
  cases s <;> simp [Fetch.isLoading, Fetch.error?]

def Fetch.message : Fetch → String
  | .idle => "Nothing yet"
  | .loading => "Loading…"
  | .failed e => s!"Failed: {e}"
  | .loaded d => s!"{d.length} items"

#eval (Fetch.loaded [1, 2, 3]).message`);
    md(r`Leave a case out of ‹message›, and Lean refuses the definition, naming the case:

‹‹‹
def Fetch.message' : Fetch → String
  | .idle => "Nothing yet"
  | .loading => "Loading…"
  | .failed e => s!"Failed: {e}"
-- error: Missing cases:
-- (loaded _)
‹‹‹`.replace(/‹‹‹/g, "```"));
    md(r`A state changes by events. Each event is a constructor too, and the step function says what each one does to each state. A ‹loaded› state can only come from ‹loading›, or be one already:`);
    lean(r`inductive Event where
  | start
  | fail (error : String)
  | succeed (data : List Nat)

def Fetch.step : Fetch → Event → Fetch
  | _, .start => .loading
  | .loading, .fail e => .failed e
  | .loading, .succeed d => .loaded d
  | s, _ => s`);
    lx(r`theorem hasData_iff (s : Fetch) : hasData s = true ↔ ∃ d, s = .loaded d := by`, r`Define ‹hasData›: ‹true› exactly for a loaded state. Then the statement, that it is true exactly when the state is ‹loaded› with some data, is checked case by case, and fails until your definition is written.`, r`  cases s <;> simp [hasData]`, [
      r`Match on the state, as ‹Fetch.isLoading› does: ‹.loaded _› gives ‹true›, anything else ‹false›.`,
      r`‹def hasData : Fetch → Bool | .loaded _ => true | _ => false›, on three lines.`,
    ], { start: "  cases s <;> simp [hasData]", def: { start: "def hasData (s : Fetch) : Bool := sorry", solution: "def hasData : Fetch → Bool\n  | .loaded _ => true\n  | _ => false", forbid: [] } });
    lx(r`theorem loaded_from (s : Fetch) (e : Event) (d : List Nat) : s.step e = .loaded d → s = .loading ∨ s = .loaded d := by`, r`Prove that a step lands on ‹.loaded d› only from ‹.loading›, or from ‹.loaded d› itself.`, r`  cases s <;> cases e <;> simp [Fetch.step]`, [
      r`Split on the state and on the event: ‹cases s <;> cases e›, sixteen cases.`,
      r`In each, ‹simp [Fetch.step]› computes the step; the cases that cannot land on ‹.loaded d› have a false hypothesis.`,
    ]);
    sec("Exercises");
    ex("2^2", r`How many functions are there from ‹boolean› to ‹boolean›? Answer with a number.`, [r`A function from $A$ to $B$ has $|B|^{|A|}$ choices: a ‹boolean› for each of the two inputs.`]);
    ex("1 + 2", r`How many values has ‹{ tag: "off" } | { tag: "on"; bright: boolean }›? Answer with a number.`, [r`A sum adds: one value for ‹off›, and one ‹on› for each ‹boolean›.`]);
    ex("type: λe:E. λk:D→R. λh:E→R. h e", r`"It failed with $e$" calls the error handler. Write it as a term, in a cell of your own, and give its type.`, [r`It takes $e : E$, then the two handlers, and calls the second with $e$: $\lambda e{:}E.\, \lambda k{:}D \to R.\, \lambda h{:}E \to R.\, h\ e$.`], { hide: true });
    md(r`
> [!summary]
> A type with more values than meanings forces every reader to guess. A product (a record) multiplies the counts of its parts and reads as $\land$; a sum (a tagged union) adds them and reads as $\lor$. Give each state its own case, with only the fields it has, and the nonsense states are not values at all; a sum's type, as its handlers, promises that every case is handled.
`);
  });

  add("06-safety.chalk", "Type safety", "A program stuck with no rule to apply, the two promises a type must make about every step (progress and preservation), a looser rule that breaks one, and safety proved in Lean.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Type safety");
    md(r`
> [!goal]
> Find what "a typed program cannot go wrong" has to mean, step by step, and prove it for a small language.
`);
    md(r`In the pure λ-calculus everything is a function, so nonsense still computes: lesson 1's ‹if 2 a b› gave $a\ (a\ b)$. Real languages have data that is not a function, numbers and booleans, and there a program can reach a point where nothing applies. Let free names stand for such data, $\mathsf{tt}$ a boolean and $n$ a number:`);
    m("cbv: (λf. f n) tt");
    md(r`Call by value stops at $\mathsf{tt}\ n$. It is not a value (a value is a λ or a name on its own), and no step applies, since $\mathsf{tt}$ is not a function. The program is **stuck**: not finished, and unable to go on. A machine would crash here, or carry on with garbage. The type checker refuses it before it runs:`);
    m("type: tt : Bool, n : Nat ⊢ (λf:Nat→Nat. f n) tt");
    md(r`
> [!try]
> The checker looks at a program once, before it runs; running takes many steps. What must be true of a single step for that one check to protect them all?
`);
    sec("Two promises");
    md(r`Two things. A typed term that is not yet a value must be able to take a step, so it is not stuck now. And the term after the step must still be typed, at the same type, so that the first promise applies to it as well. Watch the second over two steps. The term has type $B$:`);
    m("type: f : A → B, x : A ⊢ (λg:A→B. λy:A. g y) f x");
    m("normal: (λg:A→B. λy:A. g y) f x", { work: true });
    md(r`
> [!try]
> What type does the middle term, $(\lambda y{:}A.\, f\ y)\ x$, have? And the last, $f\ x$?
`);
    m("type: f : A → B, x : A ⊢ (λy:A. f y) x");
    m("type: f : A → B, x : A ⊢ f x");
    md(r`$B$ each time. (Reduction drops the binders' types, so the engine prints $\lambda y.\, f\ y$: they say which terms are allowed, not how they compute.) Every step keeps the type, and at every step being typed means not being stuck, so the chain never breaks.`);
    md(r`
> [!theorem] Type safety
> - **Progress**: a closed, typed term is a value or can take a step.
> - **Preservation**: if $\Gamma \vdash M : T$ and $M$ takes a step to $M'$, then $\Gamma \vdash M' : T$.
>
> Together, by induction on the number of steps: a closed typed term never reaches a stuck term. Milner's slogan (1978) is "well-typed programs cannot go wrong"; the two halves are Wright and Felleisen's way of proving it (1994).
`);
    sec("Why both");
    md(r`Each promise can fail without the other. Take lesson 4's small language, with numbers, booleans, ‹+›, a test for zero and ‹if›, and a natural shortcut in the rule for ‹if›.`);
    md(r`
> [!mistake] An ‹if› typed by its first branch
> "‹if c then t else e› has the type of ‹t›" is simpler than asking the two branches to agree, and it lets ‹if false then 1 else true› through as a number. That term is not stuck: it steps, to ‹true›, which is a boolean. Preservation fails, and with it the chain: a typed program can now get stuck (an exercise below builds one).
`);
    md(r`Lesson 4's checker asks the branches to agree (‹if A = B›). Here is the loose one, in Lean: it calls the program a number, and the program evaluates to a boolean.`);
    lean(r`/-- A looser checker: an if has the type of its first branch, whatever the second's. -/
def typeOfLoose : Expr → Option T
  | .num _ => some .nat
  | .tt | .ff => some .bool
  | .add a b => match typeOfLoose a, typeOfLoose b with
    | some .nat, some .nat => some .nat
    | _, _ => none
  | .isZero a => match typeOfLoose a with
    | some .nat => some .bool
    | _ => none
  | .ite c t _ => match typeOfLoose c with
    | some .bool => typeOfLoose t
    | _ => none

#eval typeOfLoose (.ite .ff (.num 1) .tt)
#eval evalE (.ite .ff (.num 1) .tt)`);
    md(r`
> [!try]
> Which rule would you loosen to break progress instead, so that a typed term is stuck at once?
`);
    md(r`Let ‹isZero› accept anything. ‹isZero true› is then a boolean, and no rule evaluates it. It takes no step, so preservation, a promise about steps, is kept; progress is the half that fails.`);
    sec("Small steps and big steps");
    md(r`
> [!definition] Operational semantics
> A **small-step** semantics says what one step does, $M \to M'$: the β-steps of every cell so far. A **big-step** semantics says what a whole program evaluates to, $M \Downarrow v$, in one judgment, by recursion on the program. Progress and preservation are about small steps. The Lean evaluator of lesson 4 is big-step, so its safety theorem says it in one go: a typed program evaluates, and to a value of its type.
`);
    sec("Safety in Lean");
    md(r`For lesson 4's language, with its strict rule for ‹if›, safety is one theorem: a program with a type evaluates to a value of that type. It never gets stuck, and it never comes back with the wrong kind of value.`);
    lean(r`/-- A value's type: a number is a nat, a boolean a bool. -/
def Val.ty : Val → T
  | .num _ => .nat
  | .bool _ => .bool

theorem safety : ∀ (e : Expr) (τ : T), typeOfE e = some τ → ∃ v, evalE e = some v ∧ v.ty = τ := by
  intro e
  induction e with
  | num n => intro τ h; cases h; exact ⟨.num n, rfl, rfl⟩
  | tt => intro τ h; cases h; exact ⟨.bool true, rfl, rfl⟩
  | ff => intro τ h; cases h; exact ⟨.bool false, rfl, rfl⟩
  | add a b iha ihb =>
    intro τ h
    simp only [typeOfE] at h
    split at h
    · rename_i ha hb
      cases h
      obtain ⟨va, ea, ta⟩ := iha _ ha
      obtain ⟨vb, eb, tb⟩ := ihb _ hb
      cases va <;> cases vb <;> simp_all [Val.ty, evalE]
    · cases h
  | isZero a iha =>
    intro τ h
    simp only [typeOfE] at h
    split at h
    · rename_i ha
      cases h
      obtain ⟨va, ea, ta⟩ := iha _ ha
      cases va <;> simp_all [Val.ty, evalE]
    · cases h
  | ite c t e ihc iht ihe =>
    intro τ h
    simp only [typeOfE] at h
    split at h
    · rename_i A B hc ht he
      split at h
      · rename_i hAB
        cases h; subst hAB
        obtain ⟨vc, ec, tc⟩ := ihc _ hc
        cases vc with
        | num _ => simp [Val.ty] at tc
        | bool b =>
          cases b
          · obtain ⟨v, ev, tv⟩ := ihe _ he; exact ⟨v, by simp [evalE, ec, ev], tv⟩
          · obtain ⟨v, ev, tv⟩ := iht _ ht; exact ⟨v, by simp [evalE, ec, ev], tv⟩
      · cases h
    · cases h`);
    md(r`The proof leans on the strict rule exactly once: in the ‹ite› case, ‹subst hAB› makes the two branches' types one, so whichever branch runs has the promised type. For the loose checker the theorem is false, and this is the case that breaks.`);
    lx(`theorem typed_add_evaluates (a b : Expr) (ha : typeOfE a = some .nat) (hb : typeOfE b = some .nat) :
    ∃ n, evalE (.add a b) = some (.num n) := by`, r`Use safety: adding two typed numbers gives a number.`, `  obtain ⟨va, ea, ta⟩ := safety a _ ha
  obtain ⟨vb, eb, tb⟩ := safety b _ hb
  cases va <;> cases vb <;> simp_all [Val.ty, evalE]`, [
      r`‹safety a _ ha› gives a value of ‹a› and that its type is ‹nat›; the same for ‹b›.`,
      r`Split both values with ‹cases›: a boolean contradicts its type, two numbers add. ‹simp_all [Val.ty, evalE]›.`,
    ]);
    lx(`theorem loose_gets_stuck : ∃ e, typeOfLoose e = some .nat ∧ evalE e = none := by`, r`Find a program that the loose checker calls a number and that gets stuck: evaluation gives ‹none›.`, `  exact ⟨.add (.ite .ff (.num 1) .tt) (.num 1), rfl, rfl⟩`, [
      r`‹if false then 1 else true› is a number to the loose checker and evaluates to a boolean. Use it where a number is needed.`,
      r`‹exact ⟨.add (.ite .ff (.num 1) .tt) (.num 1), rfl, rfl⟩›: both sides compute.`,
    ]);
    md(r`
> [!note] What safety does not promise
> Safety is only as strong as the types. Haskell's ‹head› has type ‹[a] -> a›, and at the empty list it has no ‹a› to give, so it raises an error. An error the language defines is not a stuck term, so safety holds, and the program still fails. Lesson 8 finds types that rule the empty list out.
`);
    sec("Exercises");
    md(r`Check preservation on one more step.`);
    ex("type: f : A → B, x : A ⊢ (λg:A→B. g x) f", r`What type does $(\lambda g{:}A \to B.\, g\ x)\ f$ have, in the context $f : A \to B,\ x : A$?`, [r`The function returns $g\ x : B$.`]);
    ex("normal: (λg:A→B. g x) f", r`Reduce $(\lambda g{:}A \to B.\, g\ x)\ f$. By preservation, the result has the same type.`, [r`One β-step.`]);
    md(r`
> [!summary]
> Without types a program can get stuck: not a value, and no rule applies. The checker runs once, so a type has to promise something about every step: progress (a typed term is a value or takes a step) and preservation (a step keeps the type). Loosen a rule and one of them fails: an ‹if› typed by one branch breaks preservation, an ‹isZero› that takes anything breaks progress. Together they are type safety, proved in Lean, in its big-step form, for lesson 4's language.
`);
    md(r`Safety has lesson 4's price: $(\lambda f.\, \mathsf{pair}\ (f\ a)\ (f\ b))\ (\lambda x.\, x)$ would never get stuck, and is refused, because $f$ can have only one type. Can one term have many?`);
  });

  add("07-polymorphism.chalk", "Polymorphism", "The identity written once for every type: why a defined name can be used at many types and an argument cannot, System F, and Church numerals at every type.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Polymorphism");
    md(r`
> [!goal]
> Use one term at many types: find why a defined name can be and an argument cannot, and the quantifier that lets an argument be too.
`);
    md(r`Lesson 4 refused a harmless term: the identity, handed to a function that uses it on an $a : A$ and on a $b : B$.`);
    m("infer: a : A, b : B ⊢ (λf. pair (f a) (f b)) id");
    md(r`
> [!try]
> Now use ‹id› in both places directly. Will this have a type?
`);
    m("infer: a : A, b : B ⊢ pair (id a) (id b)", { work: true });
    md(r`It does. ‹id› is a name, and names are unfolded before inference (the first step of the work), so each use is a copy of $\lambda x.\, x$ with a type variable of its own: one becomes $A \to A$, the other $B \to B$. In the refused term the identity is the value of one variable, $f$, and a variable has one type.`);
    sec("Type schemes");
    md(r`So a name deserves a type that each use can instantiate as it likes. Its inferred type already reads that way:`);
    m("infer: id");
    md(r`$\alpha$ may be anything, and each use may choose. Written out, the type is a **scheme**, $\forall \alpha.\, \alpha \to \alpha$: for every $\alpha$, a function from $\alpha$ to $\alpha$. $K$, with scheme $\forall \alpha\, \beta.\, \alpha \to \beta \to \alpha$, can be used at two types the same way:`);
    m("infer: a : A, b : B ⊢ pair (K a b) (K b a)");
    md(r`ML and Haskell build this into ‹let›: in ‹let id = λx. x in …›, ‹id› gets the scheme $\forall \alpha.\, \alpha \to \alpha$ and each use takes its own instance, as each unfolded copy did. This is **Hindley–Milner** typing: inference stays decidable and still finds principal types, as in lesson 3. A λ-bound variable still has one type.`);
    sec("Quantifiers inside types");
    md(r`Lesson 4's term needs more than schemes. Its function, $\lambda f.\, \mathsf{pair}\ (f\ a)\ (f\ b)$, wants an argument that works at every type, so its type would begin $(\forall \alpha.\, \alpha \to \alpha) \to \cdots$: a $\forall$ to the left of an arrow. A scheme can only put $\forall$ in front of a whole type. The fix is to make $\forall$ a type like any other, and types something a term can take and be given.`);
    md(r`
> [!definition] System F (Girard, 1972; Reynolds, 1974)
> Types may quantify over types: $\forall \alpha.\, T$. A term may take a type as an argument, $\Lambda \alpha.\, M$, and be given one, $M\ [T]$, which puts $T$ for $\alpha$. The polymorphic identity is $\mathit{id} = \Lambda \alpha.\, \lambda x{:}\alpha.\, x : \forall \alpha.\, \alpha \to \alpha$, and $\mathit{id}\ [A] : A \to A$.
`);
    md(r`Lesson 4's term becomes $(\lambda f{:}\forall \alpha.\, \alpha \to \alpha.\, \langle f\ [A]\ a,\ f\ [B]\ b \rangle)\ \mathit{id}$, of type $A \times B$: $f$ is given $A$ in one place and $B$ in the other. Lean's ‹∀ α : Type› is System F's quantifier, and a type is an argument like any other:`);
    lean(r`/-- The polymorphic identity: given a type, the identity on it. -/
def polyId : ∀ α : Type, α → α := fun _ x => x

/-- Lesson 4's term: a function whose argument must work at every type. -/
def onBoth (f : ∀ α : Type, α → α) : Nat × String := (f Nat 1, f String "b")

#eval onBoth polyId`);
    sec("Numerals at every type");
    md(r`Church numerals hit the same wall. A numeral iterates, $2\ f\ a = f\ (f\ a)$, at any type. Used twice by name, it types; passed in as an argument, it does not:`);
    m("infer: f : A → A, a : A, g : B → B, b : B ⊢ pair (2 f a) (2 g b)");
    m("infer: f : A → A, a : A, g : B → B, b : B ⊢ λn. pair (n f a) (n g b)");
    md(r`In System F a numeral has one type that covers every use, $\mathsf{Nat} = \forall \alpha.\, (\alpha \to \alpha) \to \alpha \to \alpha$, and a function that takes a numeral can use it at any type it likes. In Lean, used at ‹Nat› to read it and at ‹String› for fun:`);
    lean(r`/-- Church numerals in System F: a numeral works at every type. -/
def CNat := ∀ α : Type, (α → α) → α → α

def czero : CNat := fun _ _ x => x
def csucc (n : CNat) : CNat := fun α f x => f (n α f x)
def cadd (m n : CNat) : CNat := fun α f x => m α f (n α f x)
def cmul (m n : CNat) : CNat := fun α f => m α (n α f)
def two : CNat := csucc (csucc czero)
def three : CNat := csucc two

/-- Read a numeral by using it at Nat. -/
def CNat.toNat (n : CNat) : Nat := n Nat (· + 1) 0

#eval (cadd two three).toNat
-- the same numeral, used at String
#eval three String (· ++ "!") "go"`);
    md(r`System F keeps lesson 4's guarantee: every term still has a normal form (Girard, 1972), although even self-application now has a type, $\lambda x{:}\forall \alpha.\, \alpha \to \alpha.\, x\ [\forall \alpha.\, \alpha \to \alpha]\ x$. What it gives up is inference: whether a term without annotations has a System F type is undecidable (Wells, 1994). So ML stops at Hindley–Milner, and Haskell goes beyond it only where the programmer writes the types.`);
    lx(`theorem six : (cmul two three).toNat = 6 := by`, r`Check that $2 \cdot 3 = 6$ with System F numerals.`, `  rfl`, [r`Everything computes: ‹rfl›.`]);
    lx(`theorem cpow_exists : ∃ p : CNat → CNat → CNat, (p two three).toNat = 8 := by`, r`Invent exponentiation: find ‹p› with ‹p two three› equal to $2^3 = 8$. ‹cmul› used ‹m› at the type ‹α›; use ‹n› at the type ‹α → α›, to iterate ‹m α›.`, `  exact ⟨fun m n α => n (α → α) (m α), rfl⟩`, [
      r`‹m α : (α → α) → α → α› turns $f$ into $f$ applied $m$ times. Do that $n$ times, and $f$ is applied $m^n$ times.`,
      r`‹exact ⟨fun m n α => n (α → α) (m α), rfl⟩›.`,
    ]);
    sec("Exercises");
    md(r`Answer with letters for type variables.`);
    ex("infer: λf. λg. λx. f (g x)", r`Infer the most general type of $\lambda f.\, \lambda g.\, \lambda x.\, f\ (g\ x)$.`, [r`$g$ first, then $f$.`]);
    ex("infer: pair", r`Infer the type of $\mathsf{pair} = \lambda a.\, \lambda b.\, \lambda s.\, s\ a\ b$.`, [r`$s$ takes $a$ and $b$ and returns anything.`]);
    ex("infer: a : A ⊢ id id a", r`In $\mathsf{id}\ \mathsf{id}\ a$, with $a : A$, the two copies of $\mathsf{id}$ are used at different types. Infer the type of the whole term.`, [r`The second $\mathsf{id}$ is used at $A \to A$, the first at $(A \to A) \to A \to A$.`]);
    md(r`
> [!summary]
> A defined name can be used at many types: each use is a copy, with its own instance of the name's scheme $\forall \alpha.\, \ldots$; ML's and Haskell's ‹let› work the same way (Hindley–Milner). A λ-bound variable has one type, so a function cannot ask for an argument that works at every type, until System F makes $\forall$ part of types and lets terms take types as arguments. Church numerals then have one type, $\forall \alpha.\, (\alpha \to \alpha) \to \alpha \to \alpha$, usable at any type; decidable inference is the price.
`);
    md(r`In System F a term can depend on a type. Can a type depend on a term: a list type that knows the list's length, so that a type can say "never the head of an empty list"?`);
  });

  add("08-dependent-types.chalk", "Dependent types", "Types that mention values: a head that cannot be given an empty list, Π-types as ∀, and Lean checking a proof by checking a type.", ({ sec, md, m, ex, lean, lx }) => {
    sec("Dependent types");
    md(r`
> [!goal]
> Write a type that mentions a value, use it to rule out the head of an empty list, and see Lean check a proof by checking a type.
`);
    md(r`Lesson 6 left a hole in safety: a ‹head› of type ‹List α → α› promises an ‹α› for every list, the empty one too.`);
    md(r`
> [!try]
> How would you write a ‹head› that never fails? What would its type have to know?
`);
    md(r`At the empty list there is nothing to return, and ‹α› may have no values at all. Either the result admits failure (‹Option α›), or the argument's type rules the empty list out. Lean's own ‹List.head› does the second:`);
    lean(r`#check @List.head
#eval [1, 2, 3].head (List.cons_ne_nil _ _)`);
    md(r`After the list ‹as› comes a second argument, of type ‹as ≠ []›: a proof that this list is not empty. That type mentions ‹as›, a value given earlier. A type that mentions a value is **dependent**.`);
    sec("Length in the type");
    md(r`Another way: put the length in the list's type. ‹Vec α n› is the type of lists of length ‹n›: ‹nil› has length $0$, and ‹cons› adds one. ‹head› asks for a ‹Vec α (n + 1)› and needs no case for ‹nil› at all, since ‹nil›'s type, ‹Vec α 0›, is never ‹Vec α (n + 1)›.`);
    lean(r`/-- Vectors: lists whose length is in their type. -/
inductive Vec (α : Type) : Nat → Type where
  | nil : Vec α 0
  | cons : α → Vec α n → Vec α (n + 1)

namespace Vec

/-- The head of a nonempty vector: there is no case for nil, because the type rules it out. -/
def head : Vec α (n + 1) → α
  | cons x _ => x

def toList : Vec α n → List α
  | nil => []
  | cons x xs => x :: xs.toList

/-- n copies of x: the result's type depends on the number given. -/
def replicate : (n : Nat) → α → Vec α n
  | 0, _ => nil
  | n + 1, x => cons x (replicate n x)

def append : Vec α n → Vec α m → Vec α (m + n)
  | nil, ys => ys
  | cons x xs, ys => cons x (append xs ys)

end Vec

#eval (Vec.cons 1 (Vec.cons 2 Vec.nil)).head
#eval (Vec.append (Vec.cons 1 (Vec.cons 2 Vec.nil)) (Vec.cons 3 Vec.nil)).toList
#check Vec.replicate 3 'a'`);
    md(r`
> [!try]
> What will Lean say to the head of ‹nil›?
`);
    lean(r`#check_failure (Vec.nil : Vec Nat 0).head`);
    md(r`A type error, found before anything runs: ‹0› is not ‹n + 1› for any ‹n›. The head of an empty vector is not a failure at run time; it is not a program at all.`);
    sec("Π-types");
    md(r`Look at ‹replicate›'s type, ‹(n : Nat) → α → Vec α n›. The type of the result depends on the value of the argument: ‹replicate 3 'a'› is a ‹Vec Char 3›.`);
    md(r`
> [!definition] Π-types
> A **dependent function type** $(x : A) \to B(x)$, also written $\Pi x{:}A.\, B(x)$, is the type of functions that take an $a : A$ to a value of type $B(a)$. When $B$ does not mention $x$, it is the arrow $A \to B$. Its rules are →I and →E grown up: $\lambda x{:}A.\, M$ has type $(x : A) \to B(x)$ when $M : B(x)$ with $x : A$ added; and if $f : (x : A) \to B(x)$ and $a : A$, then $f\ a : B(a)$, with $a$ put for $x$ in the type.
`);
    md(r`Curry–Howard comes along. Read $B(x)$ as a statement about $x$: a function taking each $x : A$ to a proof of $B(x)$ is a proof of $\forall x : A,\ B(x)$. Lean writes ‹∀ x : A, B x› and ‹(x : A) → B x› for the same type, and a proof by induction on ‹n› is such a function, built by recursion on ‹n›.`);
    sec("Type checking runs programs");
    md(r`Look at ‹append›'s type: lengths ‹n› and ‹m› give ‹m + n›. In the ‹cons› case, ‹xs› has some length ‹k› and the result, ‹cons x (append xs ys)›, has length ‹(m + k) + 1›; the type promised ‹m + (k + 1)›. The checker sees that they agree by computing: ‹+› is defined by recursion on its second argument, so ‹m + (k + 1)› reduces to ‹(m + k) + 1›. Write the type with ‹n + m› and the two sides no longer reduce to one, and Lean asks for a proof.`);
    md(r`
> [!theorem] Type checking is proof checking
> A Lean theorem is a type and its proof a term. Lean's kernel checks a proof by type checking the term, with lesson 1's rules grown to Π-types and inductive types, and with computation inside types: two types that compute to the same thing are the same type. That is why ‹rfl›, the proof that a thing equals itself, proves ‹2 + 2 = 4›.
`);
    lean(r`theorem two_plus_two : 2 + 2 = 4 := rfl`);
    lx(`theorem Vec.toList_length : ∀ (v : Vec α n), v.toList.length = n := by`, r`The list of a vector of length $n$ has length $n$: the type was telling the truth.`, `  intro v
  induction v with
  | nil => rfl
  | cons x xs ih => simp [Vec.toList, ih]`, [r`‹induction v with›: ‹nil› is ‹rfl›.`, r`For ‹cons›, unfold ‹toList› and use the hypothesis: ‹simp [Vec.toList, ih]›.`]);
    lx(`theorem Vec.eq_nil (v : Vec α 0) : v = .nil := by`, r`A vector of length $0$ can only be ‹nil›: the reason ‹head› needs no ‹nil› case, seen from the other side. Prove it.`, `  cases v
  rfl`, [r`‹cases v› leaves one case: ‹cons› would need ‹0 = k + 1›, and Lean sees that it cannot be.`, r`What is left is ‹nil = nil›: ‹rfl›.`]);
    sec("The map");
    md(r`
> [!definition] The λ-cube
> Simple types let terms depend on terms: functions. Lesson 7 let terms depend on types (System F), and this lesson types depend on terms (dependent types). The third step, types that depend on types (type operators, such as ‹List›, which takes a type to a type), gives $F_\omega$. All three together are the **calculus of constructions** (Coquand and Huet, 1988); Lean's type theory adds inductive types, such as ‹Vec›, and a hierarchy of universes.
`);
    sec("Exercises");
    ex("infer: λx. λy. λz. x z (y z)", r`The course in one cell: infer the type of $S$ without annotations. Read as a proposition, it is lesson 5's second Hilbert axiom.`, [r`It is $(A \to B \to C) \to (A \to B) \to A \to C$, with variables.`]);
    md(r`
> [!summary]
> A dependent type mentions a value: ‹as ≠ []›, ‹Vec α n›. With the length in the type, the head of an empty list is a type error, not a failure at run time. Π-types $(x : A) \to B(x)$ generalize the arrow and, read as propositions, are $\forall$: Curry–Howard reaches the quantifiers. Lean checks a proof this way: the proof is a term, and checking it is lesson 1's three rules, grown to Π-types and inductive types, with computation inside types.
`);
  });
}, { leanPrelude: true });

// ---------------------------------------------------------------------------------------------------
const manifest = {
  projects: [
    ...courses.map((c) => ({ id: c.id, title: c.title, blurb: c.blurb, kind: "course", level: c.level, path: `courses/${c.id}`,
      ...(c.leanPrelude ? { leanPrelude: true } : {}),
      lessons: c.lessons.map((l) => ({ file: l.file, title: l.title, blurb: l.blurb,
        ...(l.apps ? { apps: l.apps.map((a) => ({ file: a.file, title: a.title, blurb: a.blurb })) } : {}) })) })),
    { id: "explorations", title: "Explorations", kind: "collection", path: "",
      blurb: "Notebooks that show what ChalkMath does: a tour, Fourier series drawing a llama, and order theory with its proofs in Lean.",
      lessons: [
        { file: "welcome.chalk", title: "Welcome to ChalkMath", blurb: "A short tour: running cells, reading the steps, and one example from each area." },
        { file: "llamas.chalk", title: "Drawing llamas with circles", blurb: "Fourier series from inner products to epicycles, ending with a llama drawn by spinning circles." },
        { file: "order-lattices.chalk", title: "Order and lattices", blurb: "Part I of From Zero to Propagators: partial orders, joins and meets, monotone maps and fixed points, with the proofs in Lean cells." },
      ] },
  ],
};
// a practice topic for a question no lesson asks is a table out of date
const notebooksOf = (c) => c.lessons.flatMap((l) => [l, ...(l.apps ?? [])]);
const asked = new Set(courses.flatMap((c) => notebooksOf(c).flatMap((l) => l.cells.filter((x) => x.type === "exercise").map((x) => x.src))));
const unused = Object.keys(PRACTICE).filter((q) => !asked.has(q));
if (unused.length) throw new Error(`PRACTICE names questions no lesson asks: ${unused.join(" | ")}`);
for (const c of courses) {
  const dir = new URL(`../../notebooks/courses/${c.id}/`, import.meta.url);
  mkdirSync(dir, { recursive: true });
  for (const l of notebooksOf(c)) {
    writeFileSync(new URL(l.file, dir), JSON.stringify({ chalk: 1, name: l.file, cells: l.cells, scenes: [] }, null, 2) + "\n");
  }
  const apps = c.lessons.reduce((n, l) => n + (l.apps?.length ?? 0), 0);
  console.log(`notebooks/courses/${c.id}: ${c.lessons.length} lessons${apps ? ` (and ${apps} application${apps === 1 ? "" : "s"})` : ""}, ${notebooksOf(c).reduce((n, l) => n + l.cells.filter((x) => x.type === "exercise").length, 0)} exercises`);
}
writeFileSync(new URL("../../notebooks/courses.json", import.meta.url), JSON.stringify(manifest, null, 2) + "\n");
console.log(`notebooks/courses.json: ${manifest.projects.length} projects`);
