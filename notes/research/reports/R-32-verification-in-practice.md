# R-32: What the verification discipline caught in practice

Assessment of the Game of Life formalization (2026-11-14 – 11-16), from the git history (121
commits), the notes (`N-22` progress log, `implementation-plan.md`, reports `R-18`–`R-31`), the
`*False.lean` refutation files, the coordinator's transcript and the 45 sub-agent transcripts
(with their task briefs).

## Two mechanisms, distinguished by intent

* **Adversarial checks (audits, proof challenges).** Work whose *goal is to catch errors*: the
  startup and kernel audits, sanity theorems and counterexamples, refutation attempts, numerical
  satisfiability checks, source audits, exact validation runs.
* **Swiss-watch verification.** Work whose *goal is to advance the theory* — prove the next lemma,
  compose the next step, state the next definition — and which fails in a way that points to an
  upstream error. The failure need not be a compile error: it can be an agent realizing that an
  expected statement is not provable because of something upstream, or that a downstream result
  or definition cannot even be stated properly; it can also be a downstream design step that cannot
  be built on an upstream component.

The question is which of the two actually caught the errors.

## Summary

* **Almost every substantive error was caught by Swiss-watch verification.** Every one of the four
  vacuous conditional theorems, and every genuine design or definition error found by Lean, was
  found by an agent whose brief was to *advance*: "Halt lemma for the simulator", "Route separation
  geometry", "Discharge IncSep completely", "Discharge DecSep", "DiagValid append lemma", "Compose
  inc_step", "Machine encoding and inc activation". None was found by a task whose purpose was to
  look for errors.
* **Dedicated adversarial work caught little after the start.** The startup and kernel audits had no
  findings, and no kernel or sanity file ever changed. The kernel sanity theorems never flagged a
  later error. The exact simulation of 11 programs (`R-31`) passed while two design defects were
  present. The one adversarial mechanism with a real catch was the **numerical satisfiability
  check** — and it was introduced *because* Swiss-watch failures had repeatedly exposed
  unsatisfiable "far until it interacts" clauses. No adversarial proof challenge was ever run
  against the separation structures when they were introduced; such a challenge would plausibly
  have caught the vacuities earlier.
* **Vacuity is invisible to compilation and to the axiom audit.** Four compiled, audited results
  were vacuous (their hypotheses unsatisfiable), twice making the headline corollary vacuous
  (`[inc 0, halt]` had no `MachineSteps`). They were exposed because the next step of the plan was
  to *discharge* the hypothesis, typically within 1–1.5 hours of their introduction.

## Swiss-watch evidence

### (a) A downstream fact could not be proved because of an upstream error

| # | Advancing task (brief) | What failed downstream | Upstream error | Fix |
| --- | --- | --- | --- | --- |
| 1 | "Halt lemma for the simulator" | halt glider never reaches the halt cell: "`haltCell` is never alive … proved as `haltCell_not_hit`" | wrong definition `haltCell` (MachineState agent had flagged it "not checked") | `haltCellC` (`2906e93`) |
| 2 | same halt agent, and independently "Route separation geometry" | "One generation before `meetT`, the glider's 5×5 box touches the reflector's box … `inc_step_of_plan` is vacuous as currently stated" (`not_far_before_meet`, `rfIn_near`) | `RouteSep`/`RouteSepM`, accepted by the coordinator | corner windows `RouteSepX`, joint certificates (`519ac20`) |
| 3 | halt agent, general programs | `HaltSep.fly` false when an earlier `halt` corner lies on a later halt glider's path | layout `R-31` assumed one halt (all 11 test programs had one) | `Program.singleHalt` (`44325d2`, `385d3b6`) |
| 4 | "DiagValid append lemma" | "The statement is false as naively phrased … `dz2eOp` can never increment the register `RegS.ofNat 0`" | the coordinator's register model `DiagValid` | value dichotomy, static-block runs (`c5496f2`, `ca72ba7`) |
| 5 | "Compose inc_step" | "the continue control reaches ctrlAt(i+1) BEFORE the dz2e run … ends … −420; −360": `encM s'` false at the end of the step | layout timing `T_INC + 500` | margin 8500 (`6818e70`) |
| 6 | same agent | "the constant footprint of dz2e*OpR … contains the boxes of RF_J … and of the INC OR gate … FALSE as stated" | the coordinator's run-footprint emitter | unions of diagonal boxes (`9547c0a`) |
| 7 | "Route separation geometry" | `IncSep.entR` false: crude entry footprint overlaps a reflector | the activation agent's footprint | tight OR-gate footprint (`d20f264`) |
| 8 | "Discharge IncSep completely" | five fields false for every plan; "`exists_not_computablePred_everAlive` is currently vacuous" | `IncSep` (side inputs, `RF_J`) | 16-generation joint windows (`6da75a0`), proved (`48ac878`) |
| 9 | "Discharge DecSep" | every `decJz` violates `DecSep` (whole-run region, coarse gate box, short captures) | `DecSep` as delivered by "Compose the decJz step" | PreG regions, tight gate, captures +200 (`ee3a0e0`, `77dbac6`) |
| 10 | "DecSepRest … fields" agents | station/token boxes overlap neighbouring stations; "the Z box misses by one cell" | coarse earlier certificates | tighter certificates (`f58d06a`) |
| 11 | "Prove Life computes every partrec" (and the coordinator before it) | the output cannot be read at the first generation the halt cell is alive: "salvos may still be on their way to register 0 at that point" | the target statement drafted in `N-12` | eventual form `∃ T, ∀ t ≥ T` (`72c23d1`) |

Lean then turned several of these findings into permanent refutation theorems (`haltCell_not_hit`,
`not_far_before_meet`, `rfIn_near`, `isep_not_fl1`, `isep_not_flyC`, …, `dsep_old_region_gate`).
That step is adversarial in form, but it came *after* the downstream discovery.

### (b) A downstream result or definition could not be stated properly

* **Phases mod 4** ("Machine encoding and inc activation"): "A `DiagValid` queue cannot hold salvos
  emitted at different phases mod 4". The register runs needed the activation time mod 4, but the
  layout fixed it only mod 30, so the inc and dec steps could not be stated with one run each.
  Fixed by salvo phases and 8 run variants (`976b0f6`).
* **The increment certificate did not plug into the layout**: the layout drives the increment
  gate at a different time than the certified `dz2iAll` assumed. Found while extracting data for
  `R-31`; regenerated as `dz2jAll` (`e3bae65`).
* **Layout numbering**: stating the timing lemmas showed that `R-31`'s "R-29 numbering = r0 + 1"
  must be `r0 + 2`, and that offset 5 needs new side certificates (`orSide7`, `orChainSide7`).
  Stating `LayoutLP` showed one margin was 61, not "≥ 62".
* **The decoding clause of T2** could not be written when `N-12` fixed the targets ("it needs the
  layout of the output register"). It was deferred, and only became statable — in a different
  form, see (a) #11 — once the register diagonal was formalized.
* **The kernel itself**: a generic `Rule.step` on finite sets cannot be stated for rules with birth
  at 0 ("a finite configuration would have an infinite successor"), hence the field
  `zero_notMem_birth`, with a theorem showing it is necessary.

### (c) A downstream design step could not be built on an upstream component

These were caught by search and simulation, not by Lean.
* The certified `zeroTest_decision` "cannot be used in the gun machine as it stands": its inputs
  cannot be supplied by guns or reflectors (`O1`, `O2`).
* `DZ1`'s output runs beside an emitter (`O3`).
* No route supplies `O` at a usable time (`O4`).
* `R-27`'s `O` crossed the register diagonal near block 95. This was found by `R-28`'s re-simulation for larger k.
* The push salvo could not be assembled by reflectors.

Each sent the design back upstream: decrement-from-zero (`DZ1`, then `DZ2`), re-timing gates, `REG1`.

### (d) Downstream use exposed an error in tooling

* **The slides' machine scene looked non-periodic.** The Lean fact that the idle machine is exactly
  30-periodic ("`machAt p T` must be exactly period 30") pointed to the slides' RLE decoder, not
  the data. The Lean invariant served as an oracle.
* **CI broke on two historical commits** that imported generated files not yet tracked.

### Over-claims caught downstream

Four sub-agent reports claimed more than held. Each compiled, and each was caught by the next agent asked to discharge the hypothesis:
* `inc_step_of_plan` "proved" (vacuous, #2);
* the route fix "fixed the defect" (five `IncSep` fields still false, #8);
* the decJz step "conditional only on `DecSep`" (#9);
* the conditional final corollary (vacuous at the time, #8).

## Adversarial evidence

| Check | Intent | What it caught |
| --- | --- | --- |
| Startup audit and strict kernel audit | find specification errors | no findings; the kernel was never corrected |
| Kernel sanity theorems and counterexamples | pin down the meaning of the kernel | nothing later; the birth-at-zero theorem arose while *stating* the kernel |
| Certificate fixtures (accepted and rejected, `fail_if_success`) | test the checkers | no checker defect |
| Source audit (`R-18`, "Read Life primary sources") | check the seed notes against the literature | six corrections to the notes; Durand–Róka's objection to Conway's argument (free-running guns disturbing registers), answered by terminating every stream |
| Corrections `C-1`–`C-9` | red-team informal claims while stating the goals | written at seeding, before formalization (e.g. "a gun has period 30" is false on finite configurations); they shaped the statements |
| Exact runs of 11 programs (`R-31`) | validate the layout | nothing; it passed while defects #3 and #5 were present |
| Numerical satisfiability checks of separation fields | find unsatisfiable fields before proving | **caught `DecSep` (#9)**; confirmed after each fix; reproduced the old `IncSep` defects ("The checker catches the old defect: … `flyC` failing at `j = T0c−10…T0c−1`") |
| Coordinator integration checks (build, forbidden-token scan, axiom audit) | refuse unverified sub-agent claims | process errors only (name clashes, stray files); blind to vacuity |

The numerical check was itself a *response* to Swiss-watch failures. The `DecSep` brief says:
"FIRST, before proving, check every field numerically … earlier formulations repeatedly contained
unsatisfiable 'far until it interacts' clauses".

## Assessment

1. **Swiss-watch verification did the work.** Pushing every conditional result to an
   unconditional one, for *every* program and *every* register value, exposed:
   * all four vacuous theorems;
   * the wrong halt cell;
   * the multiple-halt layout defect;
   * the small-value register gap;
   * the mod-4 phase problem;
   * the timing deficit;
   * every over-coarse footprint.

   It also forced the corrected forms of statements (the eventual output clause, `SingleHalt`,
   corner windows). Finite testing (`R-31`) had not reached these cases.
2. **The failures were often semantic rather than compile errors**: an agent concluding that "the
   statement is false as naively phrased", or that a theorem "is vacuous as currently stated", or
   that a definition (the run, the decoding clause) cannot be stated as planned. These came from
   agents trying to advance, reading the mismatch back upstream.
3. **Most of the errors were over-approximations, not a broken machine.** A box was too coarse, or
   a flight clause one generation too long; the machine of `R-31` ran correctly on its tests. But
   the formal hypothesis was false, which made the main theorem vacuous. Compilation and the axiom
   audit cannot see this; only discharging the hypothesis can.
4. **Adversarial checks were weak where it mattered.** They confirmed a sound kernel early and
   audited the sources, but no adversarial proof challenge was aimed at a new hypothesis when it
   was introduced. The cheapest effective adversarial check turned out to be numerical: evaluate
   every field on concrete programs from Lean's own definitions. A standing rule "no conditional
   theorem counts as progress until its hypothesis is either proved or numerically shown
   satisfiable" would have caught the vacuities earlier than the Swiss-watch did.
5. **Kernel-checked evolutions never revealed a wrong dynamics.** They rejected only transcription
   and generator slips. Their role was structural: they confined all risk to the separation
   hypotheses, and their exact boxes and residues are what made the footprint defects precise
   enough to find.

When `IncSep` and `DecSep` were redefined, the whole-structure refutations (`isep_not_incSep`,
`isep_not_all_machineSteps`, `dsep_not_decSep`) stopped type-checking. The field-level ones
remain.

Method: episodes were extracted (2026-11-30) by scripts over the coordinator transcript (26
episodes) and the sub-agent transcripts, classified by the task brief of the agent that found them,
then matched to commits and notes. Transcript times are UTC; git times are IST.
