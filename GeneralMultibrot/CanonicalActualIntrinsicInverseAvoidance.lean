/-
Private general-degree Multibrot AL6.3. A chosen actual avoiding
representative of an invariant intrinsic side class has the exact
admissible inverse representative on the original fine side pair.
No separate target real-coordinate alignment is an assumption: it
is reconstructed from the actual quotient class, or the literal
same-flower normalized relative turn.
-/
module
public import GeneralMultibrot.CanonicalActualIntrinsicPathImage
public import GeneralMultibrot.CanonicalActualEssentialEquivReplacement
public import GeneralMultibrot.CanonicalActualPeripheralEquivReplacement

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList GeneralMultibrot.CanonicalActualIntrinsicPathImage
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet
noncomputable section
namespace GeneralMultibrot.CanonicalActualIntrinsicInverseAvoidance
set_option maxHeartbeats 2400000

/-- Extract the precise oriented datum and genuine terminal mark
from membership in the actual intrinsic nontrivial class. -/
theorem actual_intrinsic_nontrivial_rep_marked {κ:Type*}{Q:κ→ℂ→ℂ}{k:κ→ℝ}{m:ℕ}
    (l u:κ→Fin m→ℝ)(b:SideDatum Q k m)(γ:C(I,ℂ))
    (hRep:actualIntrinsicPathRep l u (Sum.inl (Quotient.mk (actualSideSetoid Q k m) b)) γ):
    ∃b':SideDatum Q k m,b.Equiv b'∧
      ∃α:ProperIdealPath (k b'.arc.e) 0 (k b'.arc.e) univ univ,
      (α.path 0).re∈Ioo (l b'.arc.e b'.left+b'.lx) (u b'.arc.e b'.left+b'.lx)∧
      (∀t∈Ioo (0:I) 1,Q b'.arc.e (α.path t)=γ t)∧
      ∃y∈Ioo (l b'.arc.f b'.right+b'.rx) (u b'.arc.f b'.right+b'.rx),
        Tendsto (b'.arc.T∘(actualProperPath α).extend) (𝓝[<] (1:ℝ)) (𝓝[S (k b'.arc.f)] (y:ℂ)):=by
  obtain ⟨b',he,α,hα,hγ,y,hy,hLim⟩:=hRep
  have hequiv:b.Equiv b':=Quotient.exact he.symm
  have hp:Tendsto (actualProperPath α).extend (𝓝[<] (1:ℝ)) (𝓝[S (k b'.arc.e)] (α.path 1)):=by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h:=(actualProperPath α).continuous_extend.continuousAt (x:=(1:ℝ)).tendsto.mono_left
        (show 𝓝[<] (1:ℝ)≤𝓝 1 from nhdsWithin_le_nhds)
      rwa [Path.extend_one] at h
    · filter_upwards [Ioo_mem_nhdsLT one_pos] with t ht
      rw [Path.extend_apply _ ⟨ht.1.le,ht.2.le⟩]
      exact α.interior _ ht
  exact ⟨b',hequiv,α,hα,hγ,y,hy,hLim.comp hp⟩

/-- True fine inverse of the chosen actual avoiding representative
of the same global nontrivial intrinsic class. The two original
source side intervals are the exact inverses of the original target
datum, even if the representative has different integer lifts. -/
theorem actual_intrinsic_nontrivial_inverse_avoiding
    {ι κ:Type*}{Y Y':Set ℂ}{N:ι→Filter ℂ}{N':κ→Filter ℂ}
    {P:ι→ℂ→ℂ}{Q:κ→ℂ→ℂ}{h:ι→ℝ}{k:κ→ℝ}
    (HS:Sys Y N P h)(HT:Sys Y' N' Q k)
    (a:Arc P h){m:ℕ}(l u:κ→Fin m→ℝ)(b:SideDatum Q k m)
    {F T V U R:ℂ→ℂ}
    (Rd:DifferentiableOn ℂ R (S (k b.arc.e)))(Rm:MapsTo R (S (k b.arc.e)) (S (h a.e)))
    (Tm:MapsTo T (S (h a.e)) (S (k b.arc.e)))(TR:∀z∈S (k b.arc.e),T (R z)=z)
    (Um:MapsTo U (S (h a.f)) (S (k b.arc.f)))(Vm:MapsTo V (S (k b.arc.f)) (S (h a.f)))
    (VU:∀z∈S (h a.f),V (U z)=z)
    (hSquare:∀z∈S (h a.e),b.arc.T (T z)=U (a.T z))
    (hPhysical:∀z∈S (h a.e),Q b.arc.e (T z)=F (P a.e z))
    {μ ν:ℝ→ℝ}(hμ:StrictMono μ)(hν:StrictMono ν)
    (Rlo:∀x:ℝ,Tendsto R (𝓝[S (k b.arc.e)] (x:ℂ)) (𝓝 (μ x:ℂ)))
    (Vlo:∀x:ℝ,Tendsto V (𝓝[S (k b.arc.f)] (x:ℂ)) (𝓝 (ν x:ℂ)))
    (γ:C(I,ℂ))(hRep:actualIntrinsicPathRep l u (Sum.inl (Quotient.mk (actualSideSetoid Q k m) b)) γ)
    {Bad:Set ℂ}(hAvoid:∀t∈Ioo (0:I) 1,γ t∉Bad):
    ∃β:ProperIdealPath (h a.e) 0 (h a.e) univ univ,
      (β.path 0).re∈Ioo (μ (l b.arc.e b.left+b.lx)) (μ (u b.arc.e b.left+b.lx))∧
      (∃ y':ℝ,y'∈Ioo (ν (l b.arc.f b.right+b.rx)) (ν (u b.arc.f b.right+b.rx))∧
        (β.path 1).re∈a.J∧Tendsto (a.T∘(actualProperPath β).extend) (𝓝[<] 1)
          (𝓝[S (h a.f)] (y':ℂ)))∧
      (∀t∈Ioo (0:I) 1,F (P a.e (β.path t))=γ t)∧
      (∀t∈Ioo (0:I) 1,P a.e (β.path t)∉F⁻¹'Bad):=by
  obtain ⟨b',he,α,hα,hEq,y,hy,hLim⟩:=actual_intrinsic_nontrivial_rep_marked l u b γ hRep
  obtain ⟨β,hx,hEnd,hPhys,hAvoid'⟩:=actual_essential_equiv_inverse_replacement HS HT a l u b b' he
    Rd Rm Tm TR Um Vm VU hSquare hPhysical hμ hν Rlo Vlo α hα y hy hLim
    (fun t ht=>by rw [hEq t ht];exact hAvoid t ht)
  exact ⟨β,hx,hEnd,fun t ht=>(hPhys t ht).trans (hEq t ht),hAvoid'⟩

/-- Same-flower counterpart: one common actual integer translation
aligns both real endpoints, preserving the normalized relative
turn exactly. The same chosen representative is pulled back. -/
theorem actual_intrinsic_peripheral_inverse_avoiding
    {κ:Type*}{Y':Set ℂ}{N':κ→Filter ℂ}{Q:κ→ℂ→ℂ}{k:κ→ℝ}{P:ℂ→ℂ}{h:ℝ}{m:ℕ}
    (l u:κ→Fin m→ℝ)(b:PeripheralDatum κ m)(A':AF Y' (N' b.endId) (Q b.endId) (k b.endId))
    {F T R:ℂ→ℂ}(Rd:DifferentiableOn ℂ R (S (k b.endId)))(Rm:MapsTo R (S (k b.endId)) (S h))
    (TR:∀z∈S (k b.endId),T (R z)=z)
    (hPhysical:∀z∈S h,Q b.endId (T z)=F (P z))
    {μ:ℝ→ℝ}(hμ:StrictMono μ)(Rlo:∀x:ℝ,Tendsto R (𝓝[S (k b.endId)] (x:ℂ)) (𝓝 (μ x:ℂ)))
    (γ:C(I,ℂ))(hRep:actualIntrinsicPathRep (P:=Q) (h:=k) l u (Sum.inr b) γ)
    (n:ℤ){Bad:Set ℂ}(hAvoid:∀t∈Ioo (0:I) 1,γ t∉Bad):
    ∃β:ProperIdealPath h 0 0 (Ioo (μ (l b.endId b.left+n)) (μ (u b.endId b.left+n)))
      (Ioo (μ (l b.endId b.right+(n+b.turn:ℤ))) (μ (u b.endId b.right+(n+b.turn:ℤ)))),
      (∀t∈Ioo (0:I) 1,F (P (β.path t))=γ t)∧
      ∀t∈Ioo (0:I) 1,P (β.path t)∉F⁻¹'Bad:=by
  obtain ⟨s,α,hα,hβ,hγ⟩:=hRep
  have ha:(α.path 0).re+((n-s:ℤ):ℝ)∈Ioo (l b.endId b.left+n) (u b.endId b.left+n):=by
    push_cast
    exact ⟨by linarith [hα.1],by linarith [hα.2]⟩
  have hb:(α.path 1).re+((n-s:ℤ):ℝ)∈Ioo (l b.endId b.right+(n+b.turn:ℤ)) (u b.endId b.right+(n+b.turn:ℤ)):=by
    push_cast at hβ ⊢
    exact ⟨by linarith [hβ.1],by linarith [hβ.2]⟩
  obtain ⟨β,_,_,hEq,hBad⟩:=actual_peripheral_equiv_inverse_replacement (Y:=univ) (P:=P) A'
    Rd Rm TR hPhysical hμ Rlo α (n-s) ha hb (fun t ht=>by rw [hγ t ht];exact hAvoid t ht)
  exact ⟨β,fun t ht=>(hEq t ht).trans (hγ t ht),hBad⟩

end GeneralMultibrot.CanonicalActualIntrinsicInverseAvoidance
