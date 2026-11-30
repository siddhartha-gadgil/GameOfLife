# R-32: What the verification discipline caught in practice

Assessment of the Game of Life formalization (2026-11-14 – 11-16), from the git history (121
commits), the notes (`N-22` progress log, `implementation-plan.md`, reports `R-18`–`R-31`), the
`*False.lean` refutation files, the coordinator's transcript and 45 sub-agent transcripts.
Question: did the small kernel, sanity checks, proof challenges ("discharge every hypothesis") and
kernel-checked evolutions ("swiss-watch verification") catch real mistakes, and which ones?

## Summary

* **No error was ever found in the kernel or in a certified evolution.** The startup and kernel
  audits recorded no findings; no `life_cert` / `life_reaction` certificate was ever rejected
  because the Life dynamics differed from what the design claimed (rejections were transcription
  or generator slips, caught instantly).
* **The serious errors were all in the glue: hypotheses of conditional theorems.** Four times a
  theorem compiled, passed the axiom audit, and was reported as progress, while its hypothesis was
  *unsatisfiable* — so the theorem was vacuous. Twice this made the headline corollary vacuous
  (formally: `[inc 0, halt]` had no `MachineSteps`). None of this is visible to compilation, the
  axiom audit or `#print axioms`. It was exposed only by the requirement to **discharge every
  hypothesis for every program** — i.e. by attempting the proof — and recorded by Lean refutation
  theorems.
* **Lean also caught genuine design/definition errors** that informal reasoning and the exact
  simulations of `R-31` (11 runs, all correct) had missed: the halt cell was never hit; programs
  with several `halt`s break the layout; the register model could not increment small values;
  the activation times were fixed only mod 30, while the register runs depend on the time mod 4.
* **Simulation caught what Lean could not**: components that are correct but unbuildable
  (zero-test supply obstructions `O1`–`O4`), and a timing deficit. After 11-15 the rule "check
  every field numerically on concrete programs before proving it" caught the `DecSep` defects
  before any proof work.
* **Kernel sanity checks were never the first detector** of a later error; their value was
  definitional (the birth-at-zero exclusion) and as regression records.

## The episodes that mattered

| # | Error | Introduced by | Revealed by | Consequence if missed | Fix |
| --- | --- | --- | --- | --- | --- |
| 1 | `RouteSep` unsatisfiable: a glider touches its own reflector one generation before the meeting | activation agent, accepted by coordinator | proof attempt; Lean refutations `not_far_before_meet`, `rfIn_near` (two agents independently) | `inc_step` vacuous | corner windows `RouteSepX` + 60-generation joint certificates (`519ac20`) |
| 2 | `IncSep` false for **every** plan: OR-gate side inputs and `RF_J` touched before interaction | coordinator + agents | discharging `IncSep`; refuted for all plans, corollary hypothesis false for `[inc 0, halt]` (`b195b26`) | **headline theorem vacuous** | 16-generation joint side windows, `RF_J` as a corner (`6da75a0`), proved (`48ac878`) |
| 3 | `DecSep` false for every `decJz`: whole-run region before the cut, coarse INC-gate box, capture windows ~97 generations short | decJz agent (delivered as "conditional only on `DecSep`") | numerical check of every field, then Lean refutation (now `dsep_old_region_gate`) | decJz step vacuous | PreG regions, tight gate footprint, captures +200 (`ee3a0e0`), proved (`77dbac6`) |
| 4 | `haltCell` never alive | MachineState agent (flagged "not checked") | proof attempt; `haltCell_not_hit` | halt lemma unprovable; corollary blocked | `haltCellC` (`2906e93`) |
| 5 | several `halt`s: an earlier halt corner lies on a later halt glider's path | layout `R-31` (all 11 test programs had one halt) | halt proof for a general program | `HaltSep` false for such programs | `Program.singleHalt` normalization (`44325d2`, `385d3b6`) |
| 6 | `DiagValid` cannot accept a salvo for small values ("`dz2eOp` can never increment `RegS.ofNat 0`") | coordinator's register model | proving an append lemma | simulation gap for small registers | value dichotomy, static-block runs `dz2mk0…7` (`c5496f2`, `ca72ba7`) |
| 7 | mod-4 phase: register runs need the activation time mod 4, layout fixes it only mod 30 | coordinator's model vs layout | composing statements | inc/dec unprovable for 3 of 4 phases | salvo phases, 8 run variants (`976b0f6`) |
| 8 | constant-box run footprints contain `RF_J` and the INC gate | coordinator's emitter | checking the box facts | separation hypothesis false | unions of diagonal boxes `BU` (`9547c0a`) |
| 9 | crude entry footprint overlaps a reflector (merge unit, copy 0) | activation agent | separation proof from the Lean formulas | `IncSep.entR` false | tight certified OR-gate footprint (`d20f264`) |
| 10 | station/token boxes overlap neighbouring stations | earlier certificates | `DecSepRest` proofs | fields unprovable (cells actually ≥ 13 away) | tighter certificates, `dsepI_tight` (`f58d06a`) |
| 11 | inc timing: the continue reaches the next unit 360–420 generations before the increment ends | layout rule `T_INC + 500` | numerical probe while composing `inc_step` | `encM s'` false at the end of the step | margin 8500 (`6818e70`) |
| 12 | increment certificate assumed a different control time than the layout | coordinator | assembly (data extraction for `R-31`) | theorem does not fit the layout | regenerated `dz2jAll` (`e3bae65`) |
| 13 | output clause "read at the first generation `c` is alive" | coordinator's note `N-12` | formalizing (salvos still in flight then) | output clause false/unprovable | eventual form `∃ T, ∀ t ≥ T` (`72c23d1`) |

Lean-caught errors that were caught *instantly* and had no consequence: a mistranscribed
gate window, a wrong literal (2048 vs 6144), an inequality slip, two generator bugs (a too-coarse
box covering the detector path for k ≈ 50–100, a wrong segment start), an off-by-one margin in
`R-31` (61, not ≥ 62).

Errors caught by simulation/search, not Lean: the certified `zeroTest_decision` cannot be fed by
guns or reflectors (`O1`, `O2`); `DZ1` output beside an emitter (`O3`); no route supplies `O` at
a usable time (`O4`); `R-27`'s `O` crossing the register diagonal near block 95; the inc timing
deficit (#11). The literature review (`R-18`) corrected six statements of the seed notes and
reported Durand–Róka's objection to Conway's argument (free-running guns disturbing registers),
which the design answers by terminating every stream.

Coordinator slips outside Lean (slides): a sign flip in the grid's `ofRows` (fixed before use, from
the Lean convention), and an RLE header-parsing bug that made the machine look non-periodic — the
Lean fact that the idle machine is exactly 30-periodic is what pointed to the decoder.

Process items (no mathematical content): files committed by agents mid-work, untracked generated
files imported by committed ones (broke CI on two historical commits), duplicate declaration
names across parallel agents, RAM limits.

## Over-claims

Four reports claimed more than held — each compiled, and each was caught within 30–60 minutes by
the agent asked to discharge the hypothesis: `inc_step_of_plan` "proved" (vacuous, #1); the route
fix "fixed the defect" (five `IncSep` fields still false, #2); the decJz step "conditional only on
`DecSep`" (#3); the conditional final corollary (vacuous at the time, #2).

## Assessment by mechanism

| Mechanism | Real errors caught | Character |
| --- | --- | --- |
| Discharging hypotheses ("prove it for every program") | #1–#10, #13 | **decisive**; the only defence against vacuous conditional theorems |
| Lean refutation theorems (`*False.lean`, `not_far_before_meet`, `haltCell_not_hit`) | settled #1–#4 | turned "looks too close" into a proof; permanent regression record |
| Numerical checks on Lean-exported data | #3, #11, `O1`–`O4`, `R-27` | usually the *first* signal; predicted correctly that reformulated conditions had no false field |
| Kernel-checked evolutions | transcription/generator slips only | indirect value: exact boxes and residues forced the precise footprints behind #8–#10; confined all risk to the separation hypotheses; a trusted oracle (periodicity) |
| Kernel sanity checks / strict audits | none later | definitional (birth at 0); the kernel never needed correcting |
| Exact simulation of whole programs (`R-31`) | none of #1–#13 | showed the machine works, but tested only 11 programs, all single-halt |

**Conclusions.**

1. Most "false" fields were over-approximations (a box too coarse, a flight clause one generation
   too long), not a broken machine: the machine of `R-31` was right on its tests. But the
   formal statement was wrong, and a wrong hypothesis makes the main theorem vacuous. The
   discipline that mattered was refusing to stop at a conditional theorem.
2. The genuine design defects (several halts, the halt cell, small register values, phases mod 4)
   were found only because Lean demanded the statement for *every* program and *every* value;
   finite testing had not reached them.
3. Compilation plus a clean axiom audit is not evidence of content: four compiled, audited
   results were vacuous. A hypothesis is only as good as a proof (or at least a numerical check)
   that it is satisfiable.
4. Note: when `IncSep` and `DecSep` were redefined, the whole-structure refutations
   (`isep_not_incSep`, `isep_not_all_machineSteps`, `dsep_not_decSep`) stopped type-checking and
   were replaced by the field-level ones that remain (`isep_not_fl1`, `isep_not_flyC`, …,
   `dsep_old_region_gate`).

Method: episodes were extracted (2026-11-30) by scripts over the coordinator transcript (26
episodes) and the sub-agent transcripts, then matched to commits and notes; times in the
transcripts are UTC, git times IST.
