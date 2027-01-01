/- Private general-degree AL6.3. Starting with the ACTUAL original
fine gap and its literal target image, reconstruct the near/far
covering deck alignment and both true source mark intervals.
Then pull back any actual avoiding representative of the same
intrinsic target class. No hypothesized equality of source and
target side intervals or independently chosen inverse lift. -/
module
public import GeneralMultibrot.CanonicalActualALAlignedCover
public import GeneralMultibrot.CanonicalActualIntrinsicInverseAvoidance

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualALCoverPinning GeneralMultibrot.CanonicalActualALAlignedCover
open GeneralMultibrot.CanonicalActualIntrinsicInverseAvoidance GeneralMultibrot.CanonicalActualIntrinsicPathImage
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
noncomputable section
namespace GeneralMultibrot.CanonicalActualALAlignedIntrinsicInverse
set_option maxHeartbeats 2100000

/-- A consecutive actual marked interval with no extra interior
mark. All endpoint interval comparisons use this literal mark set.
-/
def ConsecutiveRealMarked (M:Set ℝ)(l u:ℝ):Prop:=l∈M∧u∈M∧Disjoint (Ioo l u) M

theorem actual_AL_aligned_intrinsic_nontrivial_inverse
    {ι κ:Type*}{Y Y':Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(HT:Sys Y' N' Q k)(a:Arc P h){m:ℕ}
    (l u:κ→Fin m→ℝ)(b:SideDatum Q k m){F:ℂ→ℂ}
    (L:MarkedCoverIso (P a.e) (Q b.arc.e) F (h a.e) (k b.arc.e))
    (M:MarkedCoverIso (P a.f) (Q b.arc.f) F (h a.f) (k b.arc.f))
    {S₀ S₁ T₀ T₁:Set ℝ}
    (hLMarks:∀x:ℝ,x∈S₀↔L.b x∈T₀)(hMMarks:∀x:ℝ,x∈S₁↔M.b x∈T₁)
    (hT₀:∀x:ℝ,∀n:ℤ,x∈T₀↔x+n∈T₀)(hT₁:∀x:ℝ,∀n:ℤ,x∈T₁↔x+n∈T₁)
    {l₀ u₀ l₁ u₁:ℝ}(hS₀:ConsecutiveRealMarked S₀ l₀ u₀)(hS₁:ConsecutiveRealMarked S₁ l₁ u₁)
    (hC₀:ConsecutiveRealMarked T₀ (l b.arc.e b.left+b.lx) (u b.arc.e b.left+b.lx))
    (hC₁:ConsecutiveRealMarked T₁ (l b.arc.f b.right+b.rx) (u b.arc.f b.right+b.rx))
    (α:ProperIdealPath (h a.e) 0 (h a.e) univ univ)(τ:ProperIdealPath (k b.arc.e) 0 (k b.arc.e) univ univ)
    (hPhys:∀t∈Ioo (0:I) 1,Q b.arc.e (τ.path t)=F (P a.e (α.path t)))
    (hNear:(α.path 0).re∈Ioo l₀ u₀)
    (hNear':(τ.path 0).re∈Ioo (l b.arc.e b.left+b.lx) (u b.arc.e b.left+b.lx))
    {x y:ℝ}(hx:x∈Ioo l₁ u₁)(hy:y∈Ioo (l b.arc.f b.right+b.rx) (u b.arc.f b.right+b.rx))
    (hFar:Tendsto (a.T∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝[S (h a.f)] (x:ℂ)))
    (hFar':Tendsto (b.arc.T∘(actualProperPath τ).extend) (𝓝[<] (1:ℝ)) (𝓝[S (k b.arc.f)] (y:ℂ)))
    (γ:C(I,ℂ))(hRep:actualIntrinsicPathRep l u (Sum.inl (Quotient.mk (actualSideSetoid Q k m) b)) γ)
    {Bad:Set ℂ}(hAvoid:∀t∈Ioo (0:I) 1,γ t∉Bad):
    ∃β:ProperIdealPath (h a.e) 0 (h a.e) univ univ,
      (β.path 0).re∈Ioo l₀ u₀∧
      (∃z∈Ioo l₁ u₁,Tendsto (a.T∘(actualProperPath β).extend) (𝓝[<] (1:ℝ)) (𝓝[S (h a.f)] (z:ℂ)))∧
      (∀t∈Ioo (0:I) 1,F (P a.e (β.path t))=γ t)∧
      (∀t∈Ioo (0:I) 1,P a.e (β.path t)∉F⁻¹'Bad):=by
  obtain ⟨n,p,L',M',hL',hM',hNearEq,hFarEq,hSquare⟩:=actual_AL_aligned_essential_isos HS HT a b.arc L M α τ hPhys hFar hFar'
  have hMarkL(z:ℝ):z∈S₀↔L'.b z∈T₀:=by
    rw [hL'];change z∈S₀↔L.b z+n∈T₀
    exact (hLMarks z).trans (hT₀ _ n)
  have hMarkM(z:ℝ):z∈S₁↔M'.b z∈T₁:=by
    rw [hM'];change z∈S₁↔M.b z+p∈T₁
    exact (hMMarks z).trans (hT₁ _ p)
  obtain ⟨hLl,hLu⟩:=actual_AL_pinned_interval L'.bm L'.ba hMarkL
    hS₀.1 hS₀.2.1 hC₀.1 hC₀.2.1 hS₀.2.2 hC₀.2.2 hNear (by rw [hNearEq];exact hNear')
  obtain ⟨hMl,hMu⟩:=actual_AL_pinned_interval M'.bm M'.ba hMarkM
    hS₁.1 hS₁.2.1 hC₁.1 hC₁.2.1 hS₁.2.2 hC₁.2.2 hx (by rw [hFarEq];exact hy)
  have hLl':L'.a (l b.arc.e b.left+b.lx)=l₀:=by rw [←hLl,L'.ab]
  have hLu':L'.a (u b.arc.e b.left+b.lx)=u₀:=by rw [←hLu,L'.ab]
  have hMl':M'.a (l b.arc.f b.right+b.rx)=l₁:=by rw [←hMl,M'.ab]
  have hMu':M'.a (u b.arc.f b.right+b.rx)=u₁:=by rw [←hMu,M'.ab]
  obtain ⟨β,hβ₀,⟨z,hz,_,hβ₁⟩,hβ,hAvoid'⟩:=actual_intrinsic_nontrivial_inverse_avoiding HS HT a l u b
    L'.Rd L'.Rm L'.Tm L'.TR M'.Tm M'.Rm M'.RT hSquare L'.phys L'.am M'.am L'.alo M'.alo γ hRep hAvoid
  rw [hLl',hLu'] at hβ₀
  rw [hMl',hMu'] at hz
  exact ⟨β,hβ₀,⟨z,hz,hβ₁⟩,hβ,hAvoid'⟩

end GeneralMultibrot.CanonicalActualALAlignedIntrinsicInverse
