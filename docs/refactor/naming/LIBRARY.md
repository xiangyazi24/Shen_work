# Chemotaxis and ShiftingHabitat

The split starts at `20bff20c`. Apply [the previous map](applied.tsv) first, then the
[last eleven rows of the naming plan](renames.tsv) at this revision. Exact module
and declaration matches take priority, followed by the longest applicable prefix.
The explicit rows cover three module titles and four theorem names. The other
four rows cover the two module prefixes and two namespace prefixes.

`Chemotaxis` imports 1,388 modules directly. `ShiftingHabitat` imports 16 and
uses two modules from the first library, `Analysis.DispersalKernel` and
`Paper1.WaveRotheTrap`. Both umbrellas together reach all 1,406 modules.
The finite-block and corridor certificates are mathematical data carrying
inequalities for propagation and minorization.

## Protected modules

All 127 module roots moved with their library. In addition to the prefix changes,
the following ten have a new module title, changed references or edited text.

| Module in ShiftingHabitat | Additional edits |
|---|---|
| LocalResponse | Renamed ModelAudit and the explicit negative-value theorem. Described the signed response. |
| FavorableResponse | Renamed GlobalDynamicsTools. Its contents only changed by prefix. |
| CorrectedModel | Updated the response import and described the favorable map. |
| LinearDeterminacy | Updated the response import and model title. |
| MovingCorridor | Updated the response import. |
| SeededEnvelope | Updated the favorable-response import. |
| WeakCompetitionCoexistence | Updated the favorable-response import. |
| FiniteBlockSpreading | Clarified the corridor speed description. |
| IntermediateSpeedExclusion | Described the model and extinction hypothesis. |
| SpatialCoexistence | Renamed SpatialCoexistenceCertificate and three coexistence theorems. Updated the two uses of the persistence theorem. |

## Verification

Job 21565 built the pre-rename tree at `ae8c4f38` for the structural comparison,
then built both default targets with a fresh project build directory.
The [receipt](library-verification.txt) records both umbrellas, 9,882 tasks,
zero errors and zero warnings. No library budget overrides or diagnostic
commands remain. No old library token remains in Lean sources or the package configuration.

The original printer baseline from job 21518 was rendered with the composed
constant names before line wrapping. Both the 175 type records with sorted
axioms and the 175 separate axiom outputs matched byte for byte. The extra
printer entry beyond the 174 named roots is the module and constant
`ShiftingHabitat.SeededEnvelope`. All entries used only the three standard axioms.

The structural comparison matched all 174 named roots and all 5,183 declarations
of the 127 protected modules. It retained private qualification for two renamed
lemmas and mapped module and namespace components inside generated notation
names. Neither protected inventory contained `Chemotaxis.Paper1.rpowLip.eq_1`
under its corresponding name. Its separately printed type and proof matched
after mapping. The six explicit headline checks include all four renamed theorems.

The changed TeX sources require rebuilding `ERRATA.pdf`,
`research_notes/FARLEFT_CHI4_RESOLUTION.pdf` and
`research_notes/GENERAL_M_STABILITY_RESOLUTION.pdf`.
