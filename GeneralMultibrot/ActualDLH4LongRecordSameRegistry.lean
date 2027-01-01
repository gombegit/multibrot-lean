/- The already built long physical registry and terminal
memberships are carried to the literal named earlier domain
without rechoosing any obstacle, field, or width. -/
module
public import GeneralMultibrot.ActualDLH4NativeCompletedDecisionFamily
public import GeneralMultibrot.ActualDLOriginalNoSpiralSourceRegistry
public import GeneralMultibrot.ActualDLH4FixedFatLongTerminalRegistry
public import GeneralMultibrot.ActualB13H4NamedLongRecord
@[expose] public section
noncomputable section
open Set Function Filter Topology Complex
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualDLDoubleSewnEmbedding GeneralMultibrot.ActualDLDoubleSewnPriorRegistry
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualDLDoubleSewnPrefixSeed
open GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualDLSewnFatPrefixGeometry
open GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualALMeasuredSelection (OriginalNoSpiralSourceRegistry)
namespace GeneralMultibrot.ActualDLDoubleSewnEmbedding
set_option autoImplicit false

theorem actual_H4_reindex_same_long_registry
    {d:ℕ}{hd:2≤d}{c:ℂ}{Y Y' K Wf Bbase:Set ℂ}
    (hY:Y=Y')(A:FilledEnd Y K)(Gf:FiniteFatPrefixGeometry hd c Wf Bbase)
    {M:ℝ}{Dmax m e Nmax:ℕ}
    (Reg:OriginalNoSpiralSourceRegistry A Gf M Dmax m e Nmax):
    ∃Reg':OriginalNoSpiralSourceRegistry (reindexFilled hY rfl A) Gf M Dmax m e Nmax,
      HEq Reg' Reg:=by
  cases hY
  exact ⟨Reg,HEq.rfl⟩

/-- The selected original physical endpoints of the full named
family are exactly the terminals to which native long window
geometry applies. -/
theorem actual_H4_same_full_long_window
    {κ:Type*}{p:ℕ}{V L B:Set ℂ}{K:Fin p→Set ℂ}{i:Fin p}
    {Y' K' B₀:Set ℂ}{r:ℝ}{q:ℂ→ℂ}
    {R:FilledEnd (V\⋃j,K j) (K i)}{T:FilledEnd Y' K'}{Inc:NestedInclusion R T}
    {C:FilledEnd (R.D\R.H ''(K i∩L)) (R.H ''B)}
    {A:PrefixSeed (r:=r) (q:=q) (B₀:=B₀) R T Inc C}
    (G:κ→SelectedLaggedPrefix R T Inc C A)(J:∀x,LiteralSecondPrefix (G x))
    {Ephys Wf:Set ℂ}{d:ℕ}{hd:2≤d}{c:ℂ}
    (Gf:FiniteFatPrefixGeometry hd c Wf B₀)
    (Y:{x:κ // Full G J x}→ℂ)
    (hY:∀x,(G x.val).v (G x.val).s=R.H (Y x))
    (hW:∀x,∀l,Y x∈closure (Gf.V l).reg):
    ∀x:κ,Full G J x→∀y∈Ephys,(G x).v (G x).s=R.H y→∀l,y∈closure (Gf.V l).reg:=by
  intro x hx y _ he l
  let z:{x:κ // Full G J x}:=⟨x,hx⟩
  have he':y=Y z:=R.H.injective (he.symm.trans (hY z))
  rw [he']
  exact hW z l

end GeneralMultibrot.ActualDLDoubleSewnEmbedding
