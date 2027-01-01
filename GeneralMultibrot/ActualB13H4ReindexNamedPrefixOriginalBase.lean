/- Transport the already materialized positive named prefix
from its relative coarse physical base to the literally equal
original physical flower. All selected leaf/contact parameters
remain the same. This is done AFTER raw zero exclusion. -/
module
public import GeneralMultibrot.ActualB13H4NamedPrefixAfterRawDecision
public import GeneralMultibrot.ActualB13H4ExactNamedContactReindex
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualDLDoubleSewnEmbedding GeneralMultibrot.ActualDLDoubleSewnPrefixSeed
open GeneralMultibrot.ActualDLDoubleSewnPriorRegistry GeneralMultibrot.ActualDLLaggedPhysicalRecord
open GeneralMultibrot.ActualDLRealAttachment
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option autoImplicit false

theorem actual_H4_reindex_named_prefix_original_base
    {Y K Y' K' Z B B₀ B₁:Set ℂ}
    (R:FilledEnd Y K)(T:FilledEnd Y' K')(I:NestedInclusion R T)
    (Sew:FilledEnd Z (R.H ''B))(hBase:B₀=B₁)
    {ι κ:Type*}{YS YC:Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    {a:Arc P h}{b:Arc Q k}{f:ℂ→ℂ}
    (C:MarkedCoverIso (P a.e) (Q b.e) f (h a.e) (k b.e))
    {HT:Sys YC N' Q k}(M:MarkedFlower HT b){q:ℂ→ℂ}
    {JIdx:Type*}
    (Seed:PrefixSeed (r:=M.R.W-2) (q:=q) (B₀:=B₀) R T I Sew)
    (G:JIdx→SelectedLaggedPrefix R T I Sew Seed)
    (J:∀j,LiteralSecondPrefix (G j))
    (Mid:∀j,LiteralLaggedMiddle (N:=N) (YS:=YS) (v:=(G j).v) C M (G j).s):
    ∃Seed':PrefixSeed (r:=M.R.W-2) (q:=q) (B₀:=B₁) R T I Sew,
    ∃G':JIdx→SelectedLaggedPrefix R T I Sew Seed',
    ∃J':∀j,LiteralSecondPrefix (G' j),
    ∃Mid':∀j,LiteralLaggedMiddle (N:=N) (YS:=YS) (v:=(G' j).v) C M (G' j).s,
    HEq Seed' Seed∧HEq G' G∧HEq J' J∧
      ∀j,(G' j).x=(G j).x∧(G' j).s=(G j).s∧
        (G' j).p=(G j).p∧(G' j).v=(G j).v∧
        (Mid' j).β=(Mid j).β∧(Mid' j).t=(Mid j).t:=by
  cases hBase
  exact ⟨Seed,G,J,Mid,HEq.rfl,HEq.rfl,HEq.rfl,fun j=>⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
