/- Genuine planar Kahn--Lyubich quasi-additivity law. Analytic level
boundary reduction, actual measured harmonic panels and physical
terminal support/metric geometry, and exact final width arithmetic
are combined without assuming the law itself. -/
module
public import GeneralMultibrot.ActualPlanarPanelsQA
public import GeneralMultibrot.ActualLevelBoundaryQAReduction

@[expose] public section
noncomputable section
open Set Finset
open scoped BigOperators Classical
open GeneralMultibrot.ActualKLConditionalBounds GeneralMultibrot.ActualKLRingModuli
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.ActualPlanarLevelArch
open GeneralMultibrot.ActualPlanarHarmonicPanels GeneralMultibrot.ActualPlanarRetainedMass
open GeneralMultibrot.ActualPlanarPanelsQA GeneralMultibrot.ActualLevelBoundaryQAReduction
namespace GeneralMultibrot.ActualPlanarQuasiAdditivity
set_option maxHeartbeats 12000000

/-- Exact final strict conversion of the genuine width inequality to
the modulus inequality. -/
theorem actual_qa_final_strict {N eta delta mu Y Z:ℝ} (hN:0<N) (he:0<eta) (hd:0<delta) (hm:0<mu)
    (hY:N/delta<Y) (hZ:Z<N/(eta*delta)) (hQ:Y^2≤2*mu⁻¹*Z):
    mu<(2/eta)*delta/N:=by
  let c:=N/delta
  have hc:0<c:=div_pos hN hd
  have hY':c<Y:=hY
  have hZ':Z<c/eta:=by
    convert hZ using 1
    dsimp [c];field_simp [hd.ne',he.ne']
  have hSq:c^2<Y^2:=by nlinarith [mul_pos (sub_pos.mpr hY') hc,mul_pos (sub_pos.mpr hY') (hc.trans hY')]
  have hBig:c^2<(2*mu⁻¹/eta)*c:=calc
    _<Y^2:=hSq
    _≤2*mu⁻¹*Z:=hQ
    _<2*mu⁻¹*(c/eta):=mul_lt_mul_of_pos_left hZ' (by positivity)
    _=_:=by ring
  have hC:c<2*mu⁻¹/eta:=lt_of_mul_lt_mul_right (by simpa [pow_two] using hBig) hc.le
  have hC':c<2/(mu*eta):=by
    convert hC using 1
    field_simp [hm.ne',he.ne']
  have hMul:c*(mu*eta)<2:=(lt_div_iff₀ (mul_pos hm he)).1 hC'
  have hBound:mu<2/(eta*c):=(lt_div_iff₀ (mul_pos he hc)).2 (by simpa [mul_assoc,mul_comm,mul_left_comm] using hMul)
  convert hBound using 1
  dsimp [c];field_simp [hd.ne',he.ne',hN.ne']

/-- The actual analytic level-boundary form of planar QA, with explicit
smallness threshold depending solely on the number bound M. -/
theorem actual_level_quasi_additivity:LevelQuasiAdditivityLaw:=by
  intro eta he M hM
  let delta0:ℝ:=(72*(routeBound M:ℝ))⁻¹
  have hb:0<(routeBound M:ℝ):=by exact_mod_cast routeBound_pos M
  have hd0:0<delta0:=by unfold delta0;positivity
  refine ⟨delta0,hd0,?_⟩
  intro V W I O J delta hV hW hWV hJn hJM hd hddd hGeo hDis
  let ι:=↥J
  haveI:Nonempty ι:=⟨⟨(card_pos.1 hJn).choose,(card_pos.1 hJn).choose_spec⟩⟩
  let D0:LevelDisk V:=Classical.choice hV
  let K(j:ι):Set ℂ:=I j
  let B(j:ι):Set ℂ:=O j
  let DK(j:ι):LevelDisk (K j):=Classical.choice ((hGeo j j.2).2.2.1)
  let DO(j:ι):LevelDisk (B j):=Classical.choice ((hGeo j j.2).2.1)
  have hKO(j:ι):closure (K j)⊆B j:=(hGeo j j.2).1.2.2.2.1
  have hOW(j:ι):closure (B j)⊆W:=(hGeo j j.2).1.2.2.2.2
  have hNest(j:ι):closure (K j)⊆V:=(hKO j).trans (subset_closure.trans ((hOW j).trans (subset_closure.trans hWV)))
  have hOD:Pairwise (fun i j:ι=>Disjoint (closure (B i)) (closure (B j))):=
    fun i j hne=>hDis i i.2 j j.2 (fun h=>hne (Subtype.ext h))
  let C (j:ι):RingCoordinates V (closure (K j)):=
    Classical.choice (actual_jordan_ring_coordinates_exists D0.jordan (DK j).jordan (hNest j))
  let CW:RingCoordinates V (closure W):=Classical.choice (actual_jordan_ring_coordinates_exists D0.jordan hW hWV)
  let CO(j:ι):RingCoordinates (B j) (closure (K j)):=
    Classical.choice (actual_jordan_ring_coordinates_exists (DO j).jordan (DK j).jordan (hKO j))
  have hC(j:ι):(C j).h=physicalMod V (K j):=by rw [physicalMod_eq D0.jordan (DK j).jordan (hNest j)];rfl
  have hCW:CW.h=physicalMod V W:=by rw [physicalMod_eq D0.jordan hW hWV];rfl
  have hCO(j:ι):(CO j).h=physicalMod (B j) (K j):=by rw [physicalMod_eq (DO j).jordan (DK j).jordan (hKO j)];rfl
  have hSmall(j:ι):(C j).h<delta:=by rw [hC];exact (hGeo j j.2).2.2.2.1
  have hLargeCollar(j:ι):eta*delta<(CO j).h:=by rw [hCO];exact (hGeo j j.2).2.2.2.2
  have hN:0<(J.card:ℝ):=by exact_mod_cast hJn
  have hCard:Fintype.card ι=J.card:=Fintype.card_coe J
  let Y:ℝ:=∑j:ι,(C j).h⁻¹
  let Z:ℝ:=∑j:ι,(CO j).h⁻¹
  have hY:(J.card:ℝ)/delta<Y:=by
    have H:(∑j:ι,delta⁻¹)<∑j:ι,(C j).h⁻¹:=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _=>(inv_lt_inv₀ hd (C j).chart.af.h_pos).2 (hSmall j))
    simpa [Y,div_eq_mul_inv,hCard] using H
  have hZ:Z<(J.card:ℝ)/(eta*delta):=by
    have H:(∑j:ι,(CO j).h⁻¹)<∑j:ι,(eta*delta)⁻¹:=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
        (fun j _=>(inv_lt_inv₀ (CO j).chart.af.h_pos (mul_pos he hd)).2 (hLargeCollar j))
    simpa [Z,div_eq_mul_inv,hCard] using H
  have hδ':delta*(72*(routeBound M:ℝ))<1:=(lt_div_iff₀ (by positivity)).1 (by simpa [delta0,one_div] using hddd)
  have hh:72*(routeBound M:ℝ)<delta⁻¹:=by
    rw [← one_div]
    exact (lt_div_iff₀ hd).2 (by simpa [mul_comm] using hδ')
  have hBM:(routeBound J.card:ℝ)≤routeBound M:=by exact_mod_cast routeBound_mono hJM
  have hMass:72*(Fintype.card ι:ℝ)*routeBound (Fintype.card ι)≤Y:=by
    have H:72*(J.card:ℝ)*routeBound J.card≤72*(J.card:ℝ)*routeBound M:=by gcongr
    have H':72*(J.card:ℝ)*routeBound M<(J.card:ℝ)/delta:=by
      have :=mul_lt_mul_of_pos_left hh hN
      simpa [div_eq_mul_inv,mul_left_comm,mul_comm,mul_assoc] using this
    simpa only [hCard] using H.trans (H'.le.trans hY.le)
  have HQ:=actual_planar_harmonic_panel_QA D0 DK DO hW hWV hKO hOW hOD C CW CO hMass
  change Y^2≤2*CW.h⁻¹*Z at HQ
  rw [hCW] at HQ
  exact actual_qa_final_strict hN he hd (physicalMod_pos D0.jordan hW hWV) hY hZ HQ

/-- Unconditional actual planar QA by exact analytic level cutoffs. -/
theorem actual_planar_quasi_additivity:QuasiAdditivityLaw:=
  actual_planar_QA_from_level_boundary actual_level_quasi_additivity

end GeneralMultibrot.ActualPlanarQuasiAdditivity
