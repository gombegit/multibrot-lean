/- Exact complete reindex of a single simultaneous compressed/model
path family by the entire image of the finite reflected invariant
set. Injective marked dictionaries ensure every source orientation
occurs exactly once and every model member has its original source
label. No model width inequality and no independent path repick.
Recovered source pending fresh verification. -/
module
public import GeneralMultibrot.ActualALSameModelAllTraces
public import GeneralMultibrot.ActualALInnerInvariantPush

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet GeneralMultibrot.CanonicalActualIntrinsicPathImage
open GeneralMultibrot.CanonicalActualPaddedSideMarks
open GeneralMultibrot.ActualALTopologicalEndTransport GeneralMultibrot.ActualALTopologicalClassDictionary
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 2300000

theorem actual_AL_essential_topological_image_iff
    {ι:Type*}{Y Z:Set ℂ}{N N':ι→Filter ℂ}{P Q:ι→ℂ→ℂ}{h k:ι→ℝ}{J:ℂ→ℂ}
    (H:Sys Y N P h)(K:Sys Z N' Q k)
    (E:∀i,TopologicalEndTransport (P i) (Q i) J (h i) (k i))
    (hfib:∀i z,z∈S (h i)→∀w∈S (h i),P i z=P i w→(E i).T z=(E i).T w→z=w)
    {b:ℕ}(num num':ι→ℕ)(r r':ι→ℕ→ℝ)
    (hL:∀(i:ι)(j:Fin b),(E i).b (paddedLo num r i j)=paddedLo num' r' i j)
    (hU:∀(i:ι)(j:Fin b),(E i).b (paddedHi num r i j)=paddedHi num' r' i j)
    (x:IntrinsicClass P h b):
    EssentialMarkedPair num r x↔EssentialMarkedPair num' r' (actualIntrinsicImage H K E hfib x):=by
  cases x with
  | inl x=>trivial
  | inr x=>
    change (paddedHi num r x.endId x.left<paddedLo num r x.endId x.right+x.turn∨
      paddedHi num r x.endId x.right+x.turn<paddedLo num r x.endId x.left)↔
      (paddedHi num' r' x.endId x.left<paddedLo num' r' x.endId x.right+x.turn∨
        paddedHi num' r' x.endId x.right+x.turn<paddedLo num' r' x.endId x.left)
    have h₁: paddedHi num r x.endId x.left<paddedLo num r x.endId x.right+x.turn↔
        paddedHi num' r' x.endId x.left<paddedLo num' r' x.endId x.right+x.turn:=by
      rw [←hU,←hL,←topological_end_real_int_period]
      exact (E _).bm.lt_iff_lt.symm
    have h₂: paddedHi num r x.endId x.right+x.turn<paddedLo num r x.endId x.left↔
        paddedHi num' r' x.endId x.right+x.turn<paddedLo num' r' x.endId x.left:=by
      rw [←hU,←hL,←topological_end_real_int_period]
      exact (E _).bm.lt_iff_lt.symm
    rw [h₁,h₂]

theorem actual_AL_complete_model_representative_registry {α β γ:Type*}
    (e₁:α→β)(e₂:α→γ)(hI₁:Injective e₁)(hI₂:Injective e₂)
    (X:Finset β)(Y:Finset α)(Z:Finset γ)
    (hY:(Y:Set α)=e₁⁻¹'(X:Set β))(hZ:(Z:Set γ)=e₂ '' (Y:Set α))
    (c:↥X→α)(hc:∀x,e₁ (c x)=x.val)
    (δ:↥X→C(I,ℂ)):
    ∃e:↥X≃↥Z,∃ψ:↥Z→C(I,ℂ),
      (∀i,(e i).val=e₂ (c i)∧ψ (e i)=δ i)∧
      ∀k,ψ k=δ (e.symm k):=by
  classical
  have hM(i:↥X):c i∈Y:=by
    change c i∈(Y:Set α)
    rw [hY];change e₁ (c i)∈X;rw [hc];exact i.property
  let f:↥X→↥Z:=fun i=>⟨e₂ (c i),by
    change e₂ (c i)∈(Z:Set γ)
    rw [hZ];exact mem_image_of_mem _ (hM i)⟩
  have hF:Bijective f:=by
    constructor
    · intro i j he
      have h:=hI₂ (congrArg Subtype.val he)
      exact Subtype.ext ((hc i).symm.trans ((congrArg e₁ h).trans (hc j)))
    · intro z
      obtain ⟨a,ha,he⟩:=show z.val∈e₂ '' (Y:Set α) from hZ ▸ z.property
      have haX:e₁ a∈X:=by rw [hY] at ha;exact ha
      let i:↥X:=⟨e₁ a,haX⟩
      have h:c i=a:=hI₁ (hc i)
      exact ⟨i,Subtype.ext (by change e₂ (c i)=z.val;rw [h,he])⟩
  let e:=Equiv.ofBijective f hF
  let ψ:=fun z=>δ (e.symm z)
  exact ⟨e,ψ,fun i=>⟨rfl,by simp [ψ]⟩,fun _=>rfl⟩

end GeneralMultibrot.ActualALMeasuredSelection
