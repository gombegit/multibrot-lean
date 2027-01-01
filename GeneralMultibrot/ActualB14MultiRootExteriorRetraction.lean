/-  Simultaneously retract the finite marked plane onto the
exterior of ALL root collars. Whole relative squares are retained. -/
module
public import GeneralMultibrot.ActualB14RootExteriorClassRetraction
@[expose] public section
noncomputable section
open Set Metric Complex Function
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualNormalizedFilledEnd
namespace GeneralMultibrot.ActualB14PieceQc
set_option maxHeartbeats 3500000

theorem actual_multi_root_chart_retraction {ι:Type*}[Fintype ι]{r:ℝ}
    (χ:ι→ℂ≃ₜℂ)(hr:1<r)
    (hDis:Pairwise fun i j=>Disjoint {z:ℂ|‖χ i z‖<r} {z:ℂ|‖χ j z‖<r}):
    let P:=(range (fun i=>(χ i).symm 0))ᶜ
    let O:={z:ℂ|∀i,1≤‖χ i z‖}
    ∃J:ℂ→ℂ,ContinuousOn J P∧MapsTo J P O∧EqOn J id O:=by
  classical
  intro P O
  let J:ℂ→ℂ:=fun z=>z+∑i,(chartPush (χ i) z-z)
  have hRet(i:ι):=actual_root_chart_retract (χ i)
  have hPC(i:ι):P⊆({(χ i).symm 0}:Set ℂ)ᶜ:=by
    intro z hz he
    exact hz ⟨i,(mem_singleton_iff.1 he).symm⟩
  have hOut(z:ℂ)(hz:∀i,1≤‖χ i z‖):J z=z:=by
    simp only[J]
    rw[Finset.sum_eq_zero (s:=Finset.univ) (f:=fun i=>chartPush (χ i) z-z) (fun i _=>sub_eq_zero.2 ((hRet i).2.2 (hz i))),add_zero]
  refine ⟨J,continuous_id.continuousOn.add (continuousOn_finsetSum _ (fun i _=>
    ((hRet i).1.mono (hPC i)).sub continuous_id.continuousOn)),?_,fun z hz=>hOut z hz⟩
  intro z hz
  by_cases hh:∀i,1≤‖χ i z‖
  · rw[hOut z hh];exact hh
  · obtain ⟨i,hi⟩:=not_forall.1 hh
    have hi':‖χ i z‖<1:=lt_of_not_ge hi
    have hRest(j:ι)(hj:j≠i):1≤‖χ j z‖:=by
      by_contra! h
      exact disjoint_left.1 (hDis hj) (h.trans hr) (hi'.trans hr)
    have hEq:J z=chartPush (χ i) z:=by
      dsimp[J]
      rw[Finset.sum_eq_single (s:=Finset.univ) (f:=fun i=>chartPush (χ i) z-z) i (fun j _ hj=>sub_eq_zero.2 ((hRet j).2.2 (hRest j hj))) (by simp)]
      abel
    have hNorm:‖χ i (J z)‖=1:=by
      rw[hEq]
      have hne:‖χ i z‖≠0:=by
        intro he;exact hPC i hz ((χ i).injective ((norm_eq_zero.1 he).trans ((χ i).apply_symm_apply 0).symm))
      simp only[chartPush,(χ i).apply_symm_apply,norm_mul,norm_real,Real.norm_of_nonneg (zero_le_one.trans (le_max_left 1 _))]
      rw[max_eq_right ((one_le_inv₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))).2 hi'.le),inv_mul_cancel₀ hne]
    intro j
    by_cases e:j=i
    · subst j;exact hNorm.ge
    · by_contra! h
      exact disjoint_left.1 (hDis e) (h.trans hr) (hNorm.trans_lt hr)

theorem actual_multi_root_retract_class {ι:Type*}[Fintype ι]{r:ℝ}
    (χ:ι→ℂ≃ₜℂ)(hr:1<r)
    (hDis:Pairwise fun i j=>Disjoint {z:ℂ|‖χ i z‖<r} {z:ℂ|‖χ j z‖<r})
    {g h:ℝ→ℂ}
    (G:FullPath {z:ℂ|∀i,1≤‖χ i z‖} (g 0) (g 1) g)
    (H:FullPath {z:ℂ|∀i,1≤‖χ i z‖} (h 0) (h 1) h)
    (C:Lnd (range (fun i=>(χ i).symm 0))ᶜ g h):
    Lnd {z:ℂ|∀i,1≤‖χ i z‖} g h:=by
  obtain ⟨J,hJ,hMaps,hFix⟩:=actual_multi_root_chart_retraction χ hr hDis
  have hEnd:g 1∈(range (fun i=>(χ i).symm 0))ᶜ:=by
    rintro ⟨i,hi⟩
    have e:=G.2.1 oI i
    rw[←hi,(χ i).apply_symm_apply,norm_zero] at e;linarith
  obtain ⟨K,hK,hKm,hKe,hKf⟩:=C.full_square hEnd
  refine ⟨J∘K,hJ.comp hK hKm,(hMaps.comp hKm).mono_left (prod_mono_right landed_sub),?_,?_⟩
  · intro t ht
    constructor
    · change J (K (0,t))=g t;rw[(hKe t ht).1];exact hFix (G.2.1 ht)
    · change J (K (1,t))=h t;rw[(hKe t ht).2];exact hFix (H.2.1 ht)
  · intro t ht
    constructor
    · change J (K (t,0))=g 0;rw[(hKf t ht).1];exact hFix (G.2.1 zI)
    · change J (K (t,1))=g 1;rw[(hKf t ht).2];exact hFix (G.2.1 oI)

end GeneralMultibrot.ActualB14PieceQc
