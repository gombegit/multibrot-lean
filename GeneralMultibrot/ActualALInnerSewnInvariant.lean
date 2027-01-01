/- Exact analytic inner class reflection for the actual sewn
finite invariant family. Intrinsic width membership is preserved
by restricting the SAME analytic end system and literal two-deck
Arc, not a new conformal model. ActualALRealizes retains its
whole literal sewn path and all contact gaps; the outer ideal
end cannot begin a gap whose actual compact endpoint lies in
the filled disk. Recovered source awaiting fresh checking. -/
module
public import GeneralMultibrot.ActualALInnerInvariantReflection
public import GeneralMultibrot.ActualALSameModelAllTraces
public import GeneralMultibrot.CanonicalActualALRealizationStep

@[expose] public section
open Set Filter Topology Complex Function unitInterval
open GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalCoreArea GeneralMultibrot.CanonicalActualIntrinsicPruningSet
open GeneralMultibrot.CanonicalActualIntrinsicPathImage GeneralMultibrot.CanonicalActualFiniteIntrinsicSideList
open GeneralMultibrot.CanonicalActualALRealizationStep
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualNestedFilledEndInclusion
open GeneralMultibrot.ActualPeriodicPhysicalFullTower
noncomputable section
namespace GeneralMultibrot.ActualALMeasuredSelection
set_option maxHeartbeats 3000000

theorem actual_AL_inner_wide_reflection {p b:ℕ}{P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}
    (l u:Option (Fin p)→Fin b→ℝ)
    (x:IntrinsicClass (fun i=>P (some i)) (fun i=>h (some i)) b)
    (hx:pushInnerClass x∈ActualGlobalIntrinsicWide (P:=P) (h:=h) l u):
    x∈ActualGlobalIntrinsicWide (P:=fun i=>P (some i)) (h:=fun i=>h (some i))
      (fun i=>l (some i)) (fun i=>u (some i)):=by
  cases x with
  | inl q=>
    induction q using Quotient.inductionOn with
    | h D=>
      rcases hx with ⟨a,ha,he⟩|⟨a,ha,he⟩
      · obtain ⟨B,hB,r,W,F,G,hW,hr,hR⟩:=ha
        have hEq:(pushInnerDatum D).Equiv B:=Quotient.exact ((Sum.inl.inj he).symm.trans hB.symm)
        have hBe:B.arc.e≠none:=hEq.1 ▸ Option.some_ne_none _
        have hBf:B.arc.f≠none:=hEq.2.1 ▸ Option.some_ne_none _
        obtain ⟨D',rfl⟩:=actual_inner_datum_of_endpoints B hBe hBf
        have hD':D'.Equiv D:=side_equiv_symm ((pushInnerDatum_equiv D D').mp hEq)
        exact Or.inl ⟨Quotient.mk _ D,⟨D',Quotient.sound hD',r,W,F,G,hW,hr,hR⟩,rfl⟩
      · cases he
  | inr D=>
    rcases hx with ⟨a,ha,he⟩|⟨a,ha,he⟩
    · cases he
    · have he':a=pushInnerPeripheral D:=Sum.inr.inj he
      subst a
      exact Or.inr ⟨D,ha,rfl⟩

theorem actual_AL_inner_sewn_realization
    {p m b b':ℕ}{P:Option (Fin p)→ℂ→ℂ}{Q:Option (Fin m)→ℂ→ℂ}
    {h:Option (Fin p)→ℝ}{k:Option (Fin m)→ℝ}
    {Y₀ Y₁ K₀ K₁ Z₀:Set ℂ}{K':Fin m→Set ℂ}
    (B₀:FilledEnd Y₀ K₀)(B₁:FilledEnd Y₁ K₁)
    (W:NestedInclusion B₁ B₀){f:ℂ→ℂ}{d:ℕ}(S:MarkedReturn B₁ B₀ f d)
    (HS:Sys Z₀ (physicalF B₁.D K') Q k)
    (l u:Option (Fin p)→Fin b→ℝ)(l' u':Option (Fin m)→Fin b'→ℝ)
    (C Obst Cusp:Set ℂ)
    (F:Finset (IntrinsicClass P h b))
    (F':Finset (IntrinsicClass (fun i=>P (some i)) (fun i=>h (some i)) b))
    (hDict:∀z∈F,∃z'∈F',pushInnerClass z'=z)
    {x:IntrinsicClass (fun i=>P (some i)) (fun i=>h (some i)) b}
    (hx:ActualALRealizes (P:=P) (h:=h) (Q:=Q) (k:=k) l u l' u'
      B₁ B₀ W S C Obst Cusp (pushInnerClass x) F):
    ActualALRealizes (P:=fun i=>P (some i)) (h:=fun i=>h (some i))
      (Q:=fun i=>Q (some i)) (k:=fun i=>k (some i))
      (fun i=>l (some i)) (fun i=>u (some i)) (fun i=>l' (some i)) (fun i=>u' (some i))
      B₁ B₀ W S C Obst Cusp x F':=by
  obtain ⟨γ,hγ,h0,h1,hOut,hNo,hRep,hFin,hChoice⟩:=hx
  have hG(st:I×I):(literalGap γ st) 0∈B₁.D:=hγ (Icc.convexComb st.1 st.2 0)
  refine ⟨γ,hγ,h0,h1,hOut,hNo,(actual_inner_path_rep_iff l u x _).mpr hRep,?_,?_⟩
  · apply hFin.subset
    intro st hst
    exact ⟨hst.1,fun H=>hst.2 (actual_full_side_trivial_restrict_inner HS B₁.Dopen l' u' (hG st) H)⟩
  · intro st hst
    rcases hChoice st hst with h|⟨z,hz,hR⟩
    · exact Or.inl (actual_full_hop_restrict_inner HS B₁.Dopen l' u' (hG st) h)
    · obtain ⟨z',hz',he⟩:=hDict z hz
      refine Or.inr ⟨z',hz',(actual_inner_path_rep_iff l u z' _).mpr ?_⟩
      rwa [he]

end GeneralMultibrot.ActualALMeasuredSelection
