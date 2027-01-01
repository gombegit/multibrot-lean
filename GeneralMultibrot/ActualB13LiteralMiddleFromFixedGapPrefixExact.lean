/-  Read the H4 middle of the literal earlier path into the
physical record package after genuine two-end analytic alignment.
No new affine parameter, source path or ideal mark is chosen. -/
module
public import GeneralMultibrot.ActualB13LiteralMiddleFromFixedGapPrefix
public import GeneralMultibrot.ActualB13SelectedRecordLiteralPrefix
public import GeneralMultibrot.ActualDLLaggedPhysicalRecord
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.FoliatedRectangleFlow
open GeneralMultibrot.CanonicalActualALRealizationStep GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalActualALCoverPinning
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualDLDoubleSewnPrefixSeed
open GeneralMultibrot.ActualDLDoubleSewnPriorRegistry GeneralMultibrot.ActualDLLaggedPhysicalRecord
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 1900000

/-- The proper β is the already aligned selected literal
middle, not an arbitrary proper representative of its return
class. The completed prefix has the same raw path and split. -/
theorem actual_literal_middle_from_fixed_gap_prefix_exact
    {ι κ:Type*}{YS YT:Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}{a:Arc P h}{b:Arc Q k}
    {F:ℂ→ℂ}(C₁:MarkedCoverIso (P a.e) (Q b.e) F (h a.e) (k b.e))
    {HT:Sys YT N' Q k}(M:MarkedFlower HT b)
    {v:ℝ→ℂ}{s:ℝ}(γ:C(I,ℂ))(st:I×I)
    (hV:∀u:ℝ,v u=γ (Set.projIcc 0 1 zero_le_one u))
    (hS:s=(st.1:ℝ))(hST:st.1<st.2)(hSplit:γ st.1∉YS)
    (β:ProperIdealPath (h a.e) 0 (h a.e) univ a.J)
    (hβ:∀r∈Ioo (0:I) 1,P a.e (β.path r)=(literalGap γ st) r)
    (hLow:2≤M.lower (C₁.b (β.path 0).re))
    (hHigh:M.lower (C₁.b (β.path 0).re)≤M.R.W-2):
    ∃Mid:LiteralLaggedMiddle (N:=N) (YS:=YS) (a:=a) (v:=v) C₁ M s,Mid.β=β∧Mid.t=(st.2:ℝ):=by
  refine ⟨⟨(st.2:ℝ),?_,st.2.property.2,?_,β,?_,hLow,hHigh⟩,rfl,rfl⟩
  · rw[hS]
    exact hST
  · rw[hS,hV,show Set.projIcc 0 1 zero_le_one (st.1:ℝ)=st.1 from projIcc_of_mem _ st.1.property]
    exact hSplit
  · intro r hr
    rw[hβ r hr,hV,hS]
    change γ (Icc.convexComb st.1 st.2 r)=γ (Set.projIcc 0 1 zero_le_one
      ((st.1:ℝ)+(r:ℝ)*((st.2:ℝ)-(st.1:ℝ))))
    congr 1
    have he:((Icc.convexComb st.1 st.2 r:I):ℝ)=(st.1:ℝ)+(r:ℝ)*((st.2:ℝ)-(st.1:ℝ)):=by
      rw[Icc.coe_convexComb];ring
    rw[←he,show Set.projIcc 0 1 zero_le_one ((Icc.convexComb st.1 st.2 r:I):ℝ)=Icc.convexComb st.1 st.2 r
      from projIcc_of_mem _ (Icc.convexComb st.1 st.2 r).property]

end GeneralMultibrot.ActualNormalizedFilledEnd
