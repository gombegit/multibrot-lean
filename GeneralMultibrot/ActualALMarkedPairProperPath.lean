/- An actual proper representative of any marked class is lifted
to the SAME fixed pair of ordinary HP side intervals. Retain every
original physical parameter, or any pointwise physical property
(such as avoidance of the chosen periodic vertical).
Reconstructed source awaiting fresh verification. -/
module
public import GeneralMultibrot.ActualALIntrinsicMarkedPair
public import GeneralMultibrot.ActualALOrientedClassAvoidance
public import GeneralMultibrot.CanonicalActualALClassType

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList GeneralMultibrot.CanonicalActualPaddedSideMarks
open GeneralMultibrot.CanonicalActualIntrinsicWideRealization GeneralMultibrot.CanonicalActualALClassType
open GeneralMultibrot.ActualALProperPathCommonHP
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 4100000

def actualIntrinsicProperTest {ι:Type*}{P:ι→ℂ→ℂ}{h:ι→ℝ}{b:ℕ}
    (l u:ι→Fin b→ℝ)(x:IntrinsicClass P h b)(D:I→ℂ→Prop):Prop:=
  match x with
  | Sum.inl q=>∃E:SideDatum P h b,Quotient.mk (actualSideSetoid P h b) E=q∧
      ∃δ:ProperIdealPath (h E.arc.e) 0 (h E.arc.e) univ univ,
        (δ.path 0).re∈Ioo (l E.arc.e E.left+E.lx) (u E.arc.e E.left+E.lx)∧
        (∀t∈Ioo (0:I) 1,D t (P E.arc.e (δ.path t)))∧
        ∃y∈Ioo (l E.arc.f E.right+E.rx) (u E.arc.f E.right+E.rx),
          Tendsto E.arc.T (𝓝[S (h E.arc.e)] (δ.path 1)) (𝓝[S (h E.arc.f)] (y:ℂ))
  | Sum.inr E=>∃n:ℤ,∃δ:ProperIdealPath (h E.endId) 0 0 univ univ,
      (δ.path 0).re∈Ioo (l E.endId E.left+n) (u E.endId E.left+n)∧
      (δ.path 1).re∈Ioo (l E.endId E.right+(n+E.turn:ℤ)) (u E.endId E.right+(n+E.turn:ℤ))∧
      ∀t∈Ioo (0:I) 1,D t (P E.endId (δ.path t))

theorem actual_intrinsic_proper_test_path_iff {ι:Type*}{P:ι→ℂ→ℂ}{h:ι→ℝ}{b:ℕ}
    (l u:ι→Fin b→ℝ)(x:IntrinsicClass P h b)(γ:C(I,ℂ)):
    actualIntrinsicProperTest l u x (fun t z=>z=γ t)↔actualIntrinsicPathRep l u x γ:=by
  cases x <;> rfl

theorem actual_intrinsic_proper_test_avoid_iff {ι:Type*}{P:ι→ℂ→ℂ}{h:ι→ℝ}{b:ℕ}
    (l u:ι→Fin b→ℝ)(x:IntrinsicClass P h b)(V:Set ℂ):
    actualIntrinsicProperTest l u x (fun _ z=>z∈V)↔actualIntrinsicProperAvoiding l u x V:=by
  cases x <;> rfl

variable {ι:Type*}{Y:Set ℂ}{N:ι→Filter ℂ}{P:ι→ℂ→ℂ}{h:ι→ℝ}
    (H:Sys Y N P h){b:ℕ}(num:ι→ℕ)(r:ι→ℕ→ℝ)
    (hr:∀(e:ι)(j:ℕ),j<num e → r e j<r e (j+1))(hm:∀e,r e (num e)=r e 0+1)
    (base:ι)

theorem actual_AL_marked_pair_test_path {x:IntrinsicClass P h b}
    (J:IntrinsicMarkedPair H num r hr hm base x) (D:I→ℂ→Prop)
    (hTest:actualIntrinsicProperTest (paddedLo num r) (paddedHi num r) x D):
    ∃u∈J.first.ideal,∃v∈J.last.ideal,∃γ:Path (u:ℂ) (v:ℂ),
      (∀t∈Ioo (0:I) 1,γ t∈upperHP)∧
      ∀t∈Ioo (0:I) 1,D t (physicalHP (P base) (h base) (γ t)):=by
  let S₀:=actualIncreasingSidePartition num r hr hm
  have hClass:=J.exactClass
  cases x with
  | inl X =>
    obtain ⟨E,hE,a,c,haL,haU,hcL,hcU,w,hw,T,T',L,hA,hB⟩:=hClass
    obtain ⟨E',hE',α,hα,hαTest,y,hy,hFar⟩:=hTest
    obtain ⟨δ,hδ,hPhys,v,hv,hF⟩:=actual_AL_pin_proper_nontrivial H (paddedLo num r) (paddedHi num r)
      E E' (Quotient.exact (hE.trans hE'.symm)) α hα hy hFar
    let L₁:=E.arc.L.symm.trans L
    have hComm:∀z∈S (h E.arc.e),(T∘E.arc.T') (E.arc.T z)=T z:=by
      intro z hz;change T (E.arc.T' (E.arc.T z))=T z;rw [E.arc.L.l _ hz]
    obtain ⟨γ,hγ,_,hγP⟩:=actual_proper_marked_to_common_HP H E.arc.L L L₁ hComm
      δ (hF.comp (actual_AL_terminal_strip_limit δ))
    have hFirst:hpEndMark H L (δ.path 0).re∈J.first.ideal:=by
      rw [hA]
      refine ⟨(δ.path 0).re,?_,rfl⟩
      change (δ.path 0).re∈Ioo (S₀.lo E.arc.e a+E.lx) (S₀.hi E.arc.e a+E.lx)
      rw [haL,haU]
      exact hδ
    have hLast:hpEndMark H L₁ v∈J.last.ideal:=by
      rw [hB]
      refine ⟨v,?_,rfl⟩
      change v∈Ioo (S₀.lo E.arc.f c+E.rx) (S₀.hi E.arc.f c+E.rx)
      rw [hcL,hcU]
      exact hv
    exact ⟨_,hFirst,_,hLast,γ,hγ,fun t ht=>by rw [hγP t ht,hPhys t ht];exact hαTest t ht⟩
  | inr E =>
    obtain ⟨a,c,haL,haU,hcL,hcU,T,T',L,hA,hB⟩:=hClass
    obtain ⟨n,α,hα0,hα1,hαTest⟩:=hTest
    obtain ⟨δ,hδ0,hδ1,hPhys⟩:=actual_AL_pin_proper_peripheral H (paddedLo num r) (paddedHi num r)
      E n α hα0 hα1
    have he:((δ.path 1).re:ℂ)=δ.path 1:=by apply Complex.ext <;> simp [δ.finish.2]
    have hF:Tendsto (id∘(actualProperPath δ).extend) (𝓝[<] (1:ℝ))
        (𝓝[S (h E.endId)] ((δ.path 1).re:ℂ)):=by
      rw [id_comp,he];exact actual_AL_terminal_strip_limit δ
    obtain ⟨γ,hγ,_,hγP⟩:=actual_proper_marked_to_common_HP H (identityEndLift (P E.endId) (h E.endId))
      L L (fun _ _=>rfl) δ hF
    have hFirst:hpEndMark H L (δ.path 0).re∈J.first.ideal:=by
      rw [hA]
      refine ⟨(δ.path 0).re,?_,rfl⟩
      change (δ.path 0).re∈Ioo (S₀.lo E.endId a+((0:ℤ):ℝ)) (S₀.hi E.endId a+((0:ℤ):ℝ))
      rw [haL,haU]
      simpa using hδ0
    have hLast:hpEndMark H L (δ.path 1).re∈J.last.ideal:=by
      rw [hB]
      refine ⟨(δ.path 1).re,?_,rfl⟩
      change (δ.path 1).re∈Ioo (S₀.lo E.endId c+E.turn) (S₀.hi E.endId c+E.turn)
      rw [hcL,hcU]
      exact hδ1
    exact ⟨_,hFirst,_,hLast,γ,hγ,fun t ht=>by rw [hγP t ht,hPhys t ht];exact hαTest t ht⟩

end GeneralMultibrot.ActualALMeasuredSelection
