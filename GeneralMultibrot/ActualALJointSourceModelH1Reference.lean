/- Exact chosen analytic source side datum → same small physical
side datum → same normalized model datum → actual H1 returned
proper representatives. The model H1 star theorem is applied
to the actual dictionary image, not to an independently chosen
marked pair. Whole strip reciprocal equalities and the exact
two-deck equivalence rebase to the requested original source Arc,
with literal continuous physical projection, no global Q-injection.
Source recovery; fresh kernel verification pending. -/
module
public import GeneralMultibrot.ActualALCompleteModelRepRegistry
public import GeneralMultibrot.ActualALReferenceExactClass
public import GeneralMultibrot.ActualALH1BoundedModel

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ActualALTopologicalEndTransport GeneralMultibrot.ActualALTopologicalClassDictionary
open GeneralMultibrot.CanonicalActualIntrinsicPruningSet GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3500000

theorem actual_AL_joint_source_model_H1_reference
    {ι:Type*}{X Y Z V V':Set ℂ}{N N' M:ι→Filter ℂ}
    {P Q W:ι→ℂ→ℂ}{h k l:ι→ℝ}{J:ℂ≃ₜℂ}{j₀ Q₀:ℂ→ℂ}
    (H:Sys X N P h)(K:Sys Y N' Q k)(L:Sys Z M W l)
    (E:∀i,TopologicalEndTransport (P i) (Q i) J (h i) (k i))
    (R:∀i,TopologicalEndTransport (Q i) (P i) J.symm (k i) (h i))
    (U:∀i,TopologicalEndTransport (P i) (W i) j₀ (h i) (l i))
    (hfE:∀i z,z∈S (h i)→∀w∈S (h i),P i z=P i w→(E i).T z=(E i).T w→z=w)
    (hfU:∀i z,z∈S (h i)→∀w∈S (h i),P i z=P i w→(U i).T z=(U i).T w→z=w)
    (hRE:∀i z,z∈S (h i)→(R i).T ((E i).T z)=z)
    (hER:∀i z,z∈S (k i)→(E i).T ((R i).T z)=z)
    (hJV:MapsTo J.symm V' V)(hQ:∀z∈V,Q₀ (j₀ z)=z)
    (hj:ContinuousOn j₀ V)
    {b:ℕ}(Dsrc:SideDatum W l b)
    (x:IntrinsicClass P h b)
    (hSource:actualIntrinsicImage H L U hfU x=Sum.inl (Quotient.mk (actualSideSetoid W l b) Dsrc))
    (Good:ι→ι→C(I,ℂ)→Prop)
    (hH1:∀Dm:SideDatum Q k b,actualIntrinsicImage H K E hfE x=Sum.inl (Quotient.mk (actualSideSetoid Q k b) Dm)→
      ∃ζ:ProperIdealPath (k Dm.arc.e) 0 (k Dm.arc.e) univ Dm.arc.J,∃ξ:C(I,ℂ),
        (∀t,ξ t∈V')∧(∀t∈Ioo (0:I) 1,Q Dm.arc.e (ζ.path t)=ξ t)∧Good Dm.arc.e Dm.arc.f ξ):
    ∃Dphy:SideDatum P h b,
      x=Sum.inl (Quotient.mk (actualSideSetoid P h b) Dphy)∧
      let Dmod:=actualSideImage H K E hfE Dphy
      let Dsrc':=actualSideImage H L U hfU Dphy
      Dsrc'.Equiv Dsrc∧Dphy.arc.e=Dsrc.arc.e∧Dphy.arc.f=Dsrc.arc.f∧
      ∃ζm:ProperIdealPath (k Dmod.arc.e) 0 (k Dmod.arc.e) univ Dmod.arc.J,
      ∃ξm:C(I,ℂ),
      (∀t,ξm t∈V')∧(∀t∈Ioo (0:I) 1,Q Dmod.arc.e (ζm.path t)=ξm t)∧
      Good Dmod.arc.e Dmod.arc.f ξm∧
      ∃ζp:ProperIdealPath (h Dphy.arc.e) 0 (h Dphy.arc.e) univ Dphy.arc.J,
      ∃ζs:ProperIdealPath (l Dsrc.arc.e) 0 (l Dsrc.arc.e) univ Dsrc.arc.J,
      ∃ξp ξs:C(I,ℂ),∃n:ℤ,
        Dsrc'.lx+n=Dsrc.lx∧
        ζp.path 0=((R Dphy.arc.e).b (ζm.path 0).re:ℂ)∧
        ζs.path 0=((U Dphy.arc.e).b ((R Dphy.arc.e).b (ζm.path 0).re):ℂ)+n∧
        (∀t,ξp t=J.symm (ξm t)∧ξp t∈V∧ξs t=j₀ (ξp t)∧Q₀ (ξs t)=ξp t)∧
        ∀t∈Ioo (0:I) 1,P Dphy.arc.e (ζp.path t)=ξp t∧W Dsrc.arc.e (ζs.path t)=ξs t:=by
  classical
  cases x with
  | inr x=>cases hSource
  | inl q=>
    obtain ⟨Dphy,rfl⟩:=Quotient.exists_rep q
    let Dmod:=actualSideImage H K E hfE Dphy
    let Dsrc':=actualSideImage H L U hfU Dphy
    have hEq:Quotient.mk (actualSideSetoid W l b) Dsrc'=Quotient.mk (actualSideSetoid W l b) Dsrc:=
      Sum.inl.inj hSource
    have hEqv:Dsrc'.Equiv Dsrc:=Quotient.exact hEq
    obtain ⟨ζm,ξm,hV',hProj,hGood⟩:=hH1 Dmod rfl
    let A:=actualArcImage H K E hfE Dphy.arc
    let B:=actualArcImage H L U hfU Dphy.arc
    obtain ⟨ζp,ζs',hζp0,hζs0,hζp,hζs⟩:=actual_AL_model_reference_to_original H K L E R U hRE hER Dphy.arc A B ζm ξm hProj
    obtain ⟨ζs,n,hn,hζs',hSrc⟩:=actual_AL_same_side_reference_rebase L Dsrc' Dsrc hEq ζs'
    let ξp:C(I,ℂ):=⟨J.symm∘ξm,J.symm.continuous.comp ξm.continuous⟩
    have hPV(t:I):ξp t∈V:=hJV (hV' t)
    let ξs:C(I,ℂ):=⟨j₀∘ξp,continuousOn_univ.mp (hj.comp ξp.continuous.continuousOn (fun t _=>hPV t))⟩
    refine ⟨Dphy,rfl,hEqv,hEqv.1,hEqv.2.1,ζm,ξm,hV',hProj,hGood,ζp,ζs,ξp,ξs,n,hn,hζp0,?_,?_,?_⟩
    · rw [hζs' 0,hζs0]
    · intro t
      exact ⟨rfl,hPV t,rfl,hQ _ (hPV t)⟩
    · intro t ht
      exact ⟨hζp t ht,(hSrc t ht).trans (hζs t ht)⟩

end GeneralMultibrot.ActualALMeasuredSelection
