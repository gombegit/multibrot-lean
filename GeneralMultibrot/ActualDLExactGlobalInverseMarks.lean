/-
Complete finite source ordinary marks are the EXACT preimages of
the target circular marks under the actual globally normalized
local real degree return. This may add free auxiliary marks;
the physical closure contacts are all included. Adjacent source
sides then return over exact whole target sides.
-/
module
public import GeneralMultibrot.ActualDLGlobalOrdinaryReturn
public import GeneralMultibrot.ActualDLAdjacentMarkedCalibration
public import GeneralMultibrot.ActualDLInverseFiniteSideMarks

@[expose] public section
open Set Filter Topology Function Complex
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualJordanRingHeight
open GeneralMultibrot.ActualDLInverseFiniteSideMarks
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment
set_option maxHeartbeats 1500000

/-- Exact finite full preimage of a true finite circular mark set.
The earlier proved count is used only as an upper bound; intersect
with the exact preimage to retain the full equivalence needed by
consecutive-side calibration. -/
theorem actual_exact_finite_inverse_axis_marks {θ θ' P Q:ℂ→ℂ}{h k:ℝ}
    (RA:ReflectedOrdinaryEnd θ P h)(RB:ReflectedOrdinaryEnd θ' Q k)
    {e:ℕ}(he:0<e){μ:ℝ→ℝ}(μm:StrictMono μ)(μs:Surjective μ)
    (μp:∀x,μ (x+1)=μ x+(e:ℝ))
    {C:Set ℂ}(hC:C.Finite)(hCn:C.Nonempty)(hCN:∀q∈C,‖q‖=1):
    ∃C':Set ℂ,C'.Finite∧C'.Nonempty∧(∀q∈C',‖q‖=1)∧C'.ncard≤C.ncard*e∧
      ∀x:ℝ,RA.axisPhase x∈C'↔RB.axisPhase (μ x)∈C:=by
  obtain ⟨V,hV,_,_,hVcard,hVcover⟩:=actual_finite_inverse_axis_marks RA RB he μm μp hC hCn hCN
  let C':Set ℂ:={q|∃x:ℝ,q=RA.axisPhase x∧RB.axisPhase (μ x)∈C}
  have hSub:C'⊆V:=by
    rintro q ⟨x,rfl,hx⟩
    exact hVcover x hx
  have hCf:C'.Finite:=hV.subset hSub
  have hC'n:C'.Nonempty:=by
    obtain ⟨q,hq⟩:=hCn
    obtain ⟨y,hy⟩:=RB.axisPhase_onto_sphere (hCN q hq)
    obtain ⟨x,hx⟩:=μs y
    exact ⟨RA.axisPhase x,⟨x,rfl,by rw [hx,hy];exact hq⟩⟩
  refine ⟨C',hCf,hC'n,?_,(Set.ncard_le_ncard hSub hV).trans hVcard,?_⟩
  · rintro _ ⟨x,rfl,_⟩
    exact RA.axisPhase_norm x
  · intro x
    constructor
    · rintro ⟨y,he,hC⟩
      obtain ⟨n,hn⟩:=RA.axisPhase_fibers.1 he.symm
      have hμ:μ x=μ y+(n:ℝ)*(e:ℝ):=by rw [hn,actual_real_return_integer_period μp]
      rw [hμ,show (n:ℝ)*(e:ℝ)=((n*(e:ℤ):ℤ):ℝ) by push_cast;rfl,RB.axisPhase_period]
      exact hC
    · intro hx
      exact ⟨x,rfl,hx⟩

/-- Actual finite complete source mark list for global physical
inverse petal. The entire true compact source obstacle's circular
closure is included, and the marked preimage relation is exact. -/
theorem actual_global_inverse_mark_list {K K' U V X T T':Set ℂ}
    (A:RingCoordinates U K)(B:RingCoordinates V K')
    (RA:ReflectedOrdinaryEnd A.theta A.P A.h)(RB:ReflectedOrdinaryEnd B.theta B.P B.h)
    (hT:IsCompact T)(hTU:T⊆U)(hX:IsOpen X)(hKX:K⊆X)
    {f L:ℂ→ℂ}{μ:ℝ→ℝ}{e:ℕ}(he:0<e)(μm:StrictMono μ)(μs:Surjective μ)
    (μp:∀x,μ (x+1)=μ x+(e:ℝ))
    (hL:∀x:ℝ,Tendsto L (𝓝[S A.h] (x:ℂ)) (𝓝[S B.h] (μ x:ℂ)))
    (hComm:∀x:ℝ,∀ᶠ z in 𝓝[S A.h] (x:ℂ),B.P (L z)=f (A.P z))
    (hMap:∀z∈T\K,z∈X\K→f z∈T'\K')
    {C:Set ℂ}(hC:C.Finite)(hCn:C.Nonempty)(hCN:∀q∈C,‖q‖=1)
    (hTarget:∀q∈closure (B.theta '' (T'\K')),‖q‖=1→q∈C):
    ∃C':Set ℂ,∃m:ℕ,0<m∧m≤C.ncard*e∧∃r:ℕ→ℝ,
      (∀i<m,r i<r (i+1))∧r m=r 0+1∧
      (∀x:ℝ,RA.axisPhase x∈C'↔∃i:Fin m,∃n:ℤ,x=r i+n)∧
      (∀q∈closure (A.theta '' (T\K)),‖q‖=1→q∈C')∧
      (∀x:ℝ,RA.axisPhase x∈C'↔RB.axisPhase (μ x)∈C):=by
  obtain ⟨C',hCf,hC'n,hC'N,hCard,hMark⟩:=
    actual_exact_finite_inverse_axis_marks RA RB he μm μs μp hC hCn hCN
  obtain ⟨m,hm,hmp,r,hr,hrp,hCover⟩:=actual_sort_axis_mark_cover RA hCf hC'n hC'N
  refine ⟨C',m,hmp,hm.symm ▸ hCard,r,hr,hrp,hCover,?_ ,hMark⟩
  intro q hq hqN
  obtain ⟨x,hx⟩:=RA.axisPhase_onto_sphere hqN
  have hXMark:RA.axisPhase x∈closure (A.theta '' (T\K)):=hx.symm ▸ hq
  have hQ:=actual_global_obstacle_mark_preimage A B RA RB hT hTU hX hKX hL hComm hMap hXMark
  rw [←hx,hMark]
  exact hTarget _ hQ (RB.axisPhase_norm _)

end GeneralMultibrot.ActualDLRealAttachment
