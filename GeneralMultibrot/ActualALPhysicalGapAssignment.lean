/- Every literal completed fine gap in the actual physical time-one
domain has its true source class (or trivial/hop) in the complete
marked side dictionary. This is the physical identity-chart case
of the actual sewn gap theorem, retaining exact real mark labels. -/
module
public import GeneralMultibrot.CanonicalActualIntrinsicGapAssignment
public import GeneralMultibrot.ActualALGapRegistrySelection

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalActualPaddedSideMarks GeneralMultibrot.CanonicalActualIntrinsicPathImage
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet GeneralMultibrot.CanonicalActualIntrinsicGapAssignment
open GeneralMultibrot.CanonicalActualSewnPhysicalAccessMarks
noncomputable section
namespace GeneralMultibrot.ActualALPhysicalGapAssignment
set_option maxHeartbeats 2300000

theorem actual_physical_real_mark_identity {d:ℕ}(hd:2≤d){c:ℂ}{M:Set ℂ}{θ P:ℂ→ℂ}{h:ℝ}
    (R:ReflectedOrdinaryEnd θ P h):
    actualSewnRealRayMarks hd c M (Homeomorph.refl ℂ) R=actualRealRayMarks hd c M R:=by
  ext x
  simp only[actualSewnRealRayMarks,actualRealRayMarks,Homeomorph.refl_apply,Homeomorph.coe_refl,id_comp,comp_id]

theorem actual_AL_literal_physical_gap_assignment {d:ℕ}(hd:2≤d){c:ℂ}(hc:c∈multibrotSet d)
    {ι:Type*}{Y:Set ℂ}{K M:ι→Set ℂ}
    (hK:∀i,IsCompact (K i))(hKF:∀i,K i⊆filledJuliaSet d c)(hMK:∀i,M i⊆K i)
    {φ θ P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y (fun i=>𝓝ˢ (K i)) P h)(hY:IsOpen Y)
    (E:∀i,ExteriorPair (K i) (φ i) (θ i))(hYK:∀i,Y⊆(K i)ᶜ)
    (R:∀i,ReflectedOrdinaryEnd (θ i) (P i) (h i))
    {b:ℕ}(num:ι→ℕ)(r:ι→ℕ→ℝ)(hBound:∀i,num i≤b)(hNum:∀i,0<num i)
    (hlt:∀ (i:ι) (k:ℕ), k < num i → r i k < r i (k+1))(hper:∀i,r i (num i)=r i 0+1)
    (hMarks:∀(i:ι)(x:ℝ),x∈actualRealRayMarks hd c (M i) (R i)↔∃v:Fin (num i),∃k:ℤ,x=r i v+k)
    {p q:ℂ}(γ:Path p q)
    (hp:p∈⋃i,K i)(hpM:p∉⋃i,M i)(hq:q∈⋃i,K i)(hqM:q∉⋃i,M i)
    (hγ:∀t∈Ioo (0:I) 1,γ t∈Y):
    actualTrivialOrHopRep (P:=P) (h:=h) (b:=b) (paddedLo num r) (paddedHi num r) γ.toContinuousMap∨
      ∃a:IntrinsicClass P h b,actualIntrinsicPathRep (paddedLo num r) (paddedHi num r) a γ.toContinuousMap:=by
  obtain ⟨i,hi⟩:=mem_iUnion.1 hp
  obtain ⟨j,hj⟩:=mem_iUnion.1 hq
  have hM₀:p∉M i:=fun he=>hpM (mem_iUnion.2 ⟨i,he⟩)
  have hM₁:q∉M j:=fun he=>hqM (mem_iUnion.2 ⟨j,he⟩)
  let H₀:ℂ≃ₜℂ:=Homeomorph.refl ℂ
  have hI(T:Set ℂ):H₀ '' T=T:=by simp[H₀]
  have hE:ExteriorPair (H₀ '' K i) (φ i) (θ i):=by rw[hI];exact E i
  have hE':ExteriorPair (H₀ '' K j) (φ j) (θ j):=by rw[hI];exact E j
  have hRP(k:ι)(x:ℝ):x∈actualSewnRealRayMarks hd c (M k) H₀ (R k)↔∃v:Fin (num k),∃t:ℤ,x=r k v+t:=by
    rw[actual_physical_real_mark_identity hd]
    exact hMarks k x
  exact actual_completed_sewn_intrinsic_gap hd hc H₀ (hK i) (hK j) (hKF i) (hKF j) (hMK i) (hMK j)
    H hY hE hE' (by rw[hI];exact hYK i) (by rw[hI];exact hYK j) (R i) (R j)
    num r hBound (hNum i) (hNum j) (hlt i) (hlt j) (hper i) (hper j) (hRP i) (hRP j)
    γ (by rwa[hI]) (by rwa[hI]) (by rwa[hI]) (by rwa[hI]) hγ

end GeneralMultibrot.ActualALPhysicalGapAssignment
