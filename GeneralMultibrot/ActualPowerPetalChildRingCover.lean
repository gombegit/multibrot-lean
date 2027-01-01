/- Exact local child-ring degree inside a genuine selected
normalized z^d petal neighborhood. Count the regular fiber at
the actual fixed dividing point in the compact petal, where the
entire physical preimage component is already known. This gives
d or 1 on every regular ring fiber, avoiding a separate
monodromy computation of the local source neighborhood itself. -/
module
public import GeneralMultibrot.ActualNormalizedPowerPetalComponent
public import GeneralMultibrot.ActualDLGlobalReturnRingCover
public import GeneralMultibrot.ActualFilledFineCover
public import Mathlib.Analysis.Convex.PathConnected
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Classical
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualFineIslandLocalDegree GeneralMultibrot.ActualDLInverseCollars
open GeneralMultibrot.ActualFilledFineCover GeneralMultibrot.ActualDLRealAttachment
open GeneralMultibrot.ActualJordanRingHeight GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalStripAutomorphism GeneralMultibrot.CanonicalFullContinuum
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3000000

theorem actual_power_petal_child_ring_cover {d:ℕ}(hd:2≤d)
    {Q B K Z X₀ Y₀:Set ℂ}(hQ:IsCompact Q)(hQc:IsConnected Q)(hQf:IsPreconnected Qᶜ)(hQn:Q.Nontrivial)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hZ:IsCompact Z)(hZc:IsPreconnected Z)(hZf:IsPreconnected Zᶜ)(hZn:Z.Nontrivial)
    (hKB:K⊆B)(hZQ:Z⊆Q)
    {a:ℂ}(ha:(a^d)∈Q\Z)
    (hBcomp:connectedComponentIn ((fun z:ℂ=>z^d)⁻¹'Q) a=B)
    (hKimage:(fun z:ℂ=>z^d) '' K=Z)
    (hCritical:(0:ℂ)∈Q→(0:ℂ)∈Z∧(fun z:ℂ=>z^d)⁻¹'Z=K)
    (C:InverseCollar d 1 0 B Q X₀ Y₀):
    let e:=if (0:ℂ)∈Q then d else 1
    ∃ A₀:RingCoordinates C.U K,∃ A₁:RingCoordinates C.V Z,
      Nonempty (ActualWaveReturnCover A₀ A₁ (fun z:ℂ=>z^d) e):=by
  classical
  intro e
  let g:ℂ→ℂ:=fun z=>z^d
  have hg:criticalIter d 0=g:=by funext z;simp [criticalIter,g]
  have hg1:((criticalIter d 0)^[1])=g:=by rw [iterate_one,hg]
  have hBcomp':connectedComponentIn ((criticalIter d 0)⁻¹'Q) a=B:=by rwa[hg]
  have hMap:MapsTo g C.U C.V:=by simpa only [hg1] using C.maps
  have hMapEq:hMap.restrict=C.maps.restrict:=by
    funext z;apply Subtype.ext;exact congrFun hg1.symm z.val
  have hProp:IsProperMap hMap.restrict:=hMapEq.symm ▸ C.proper
  have hBU:B⊆C.U:=C.containsK
  have hQV:Q⊆C.V:=C.containsL
  have hK' := hKB.trans hBU
  have hZ' := hZQ.trans hQV
  have hExactB:B=C.U∩g⁻¹'Q:=by simpa only[hg1] using C.exactK
  have hShape:=actual_one_step_fine_island_shape hd (0:ℂ) hQ hQc hQf hQn
    (show criticalIter d 0 a∈Q by rw[hg];exact ha.1)
  have hBij: (0:ℂ)∉Q→BijOn g B Q:=by intro h;rw[←hBcomp',←hg];exact hShape.2 h
  have hGK:MapsTo g K Z:=hKimage ▸ mapsTo_image _ _
  have hExactK:K=C.U∩g⁻¹'Z:=by
    apply subset_antisymm
    · exact fun z hz=>⟨hK' hz,hGK hz⟩
    · intro z hz
      have hzB:z∈B:=hExactB.symm ▸ (show z∈C.U∩g⁻¹'Q from ⟨hz.1,hZQ hz.2⟩)
      by_cases h0:(0:ℂ)∈Q
      · exact (hCritical h0).2 ▸ hz.2
      · obtain ⟨w,hw,he⟩:g z∈g '' K:=hKimage.symm ▸ hz.2
        exact (hBij h0).injOn (hKB hw) hzB he ▸ hw
  have hCV:∀w∈C.V\Z,w∉criticalValueSet d 0 1:=by
    intro w hw hcw
    have hcw' := hcw
    obtain ⟨j,hj,hj'⟩:=hcw
    have hj1:j=1:=by have HH:1≤j∧j≤1:=hj;omega
    subst j
    have hw0:w=0:=hj'.symm.trans (criticalOrbit_one_of_pos (by omega:0<d) 0)
    by_cases h0:(0:ℂ)∈Q
    · exact hw.2 (hw0.symm ▸ (hCritical h0).1)
    · exact C.regularV ⟨hw.1,fun h=>h0 (hw0 ▸ h)⟩ hcw'
  have ha0:a^d≠0:=by
    intro h
    have hcv:(a^d)∈criticalValueSet d 0 1:=⟨1,⟨le_rfl,le_rfl⟩,(criticalOrbit_one_of_pos (by omega:0<d) 0).trans h.symm⟩
    exact hCV _ ⟨hQV ha.1,ha.2⟩ hcv
  have hCard₀:{z:ℂ|z∈C.U∧g z=a^d}.ncard=e:=by
    have hCard:=actual_one_step_fine_island_degree hd (0:ℂ) hQ hQc hQf hQn
      (show criticalIter d 0 a∈Q by rw[hg];exact ha.1) ha.1 ha0
    have hCC:{z:ℂ|z∈C.U∧g z=a^d}={z:ℂ|z∈B∧g z=a^d}:=by
      ext z;constructor
      · rintro ⟨hz,hz'⟩
        exact ⟨hExactB.symm ▸ (show z∈C.U∩g⁻¹'Q from ⟨hz,by change g z∈Q;rw[hz'];exact ha.1⟩),hz'⟩
      · rintro ⟨hz,hz'⟩;exact ⟨hBU hz,hz'⟩
    rw[hCC,←hBcomp',←hg]
    exact hCard
  obtain ⟨A₀⟩:=actual_ring_coordinates_exists C.openU C.simplyU C.boundedU hK hKc hKf hKn hK'
  obtain ⟨A₁⟩:=actual_ring_coordinates_exists C.openV C.simplyV C.boundedV hZ hZc hZf hZn hZ'
  have hPath:IsPathConnected (C.V\Z):=by
    have hImg:A₁.P '' S A₁.h=C.V\Z:=by
      apply subset_antisymm A₁.chart.af.maps.image_subset
      intro z hz
      obtain ⟨w,hw,he⟩:=A₁.chart.af.surj _ hz
      exact ⟨w,hw,he⟩
    rw[←hImg]
    have hne:(S A₁.h).Nonempty:=⟨(A₁.h/2:ℝ)*I,by simp[S,A₁.chart.af.h_pos]⟩
    exact ((convex_S _).isPathConnected hne).image' A₁.chart.af.diff.continuousOn
  let D:InverseCollar d 1 0 K Z X₀ Y₀:={C with
    containsK:=hK',containsL:=hZ',exactK:=by simpa only[hg1] using hExactK,
    regularV:=fun w hw=>hCV w hw}
  obtain ⟨M,_,hCover⟩:=D.actual_complement_cover hd hZ
  have hCV':∀w∈C.V\Z,id w∉criticalValueSet d 0 1:=hCV
  obtain ⟨_,_,_,_,hFib⟩:=actual_filled_fine_cover_degree hd 0 C.openU C.openV hZ.isClosed
    differentiableOn_id differentiableOn_id
    (show DifferentiableOn ℂ g C.U by fun_prop) hMap hProp (fun z hz=>by simp)
    (fun z hz=>by change g z=((criticalIter d 0)^[1]) z;rw[hg1])
    hCV' hPath ⟨hQV ha.1,ha.2⟩ hCard₀
  let MP:MapsTo g (C.U\K) (C.V\Z):=by simpa only[hg1] using M
  have hCovEq:MP.restrict=M.restrict:=by
    funext z;apply Subtype.ext;exact congrFun hg1.symm z.val
  have hCov:IsCoveringMap MP.restrict:=hCovEq.symm ▸ hCover
  have hFib':∀w∈C.V\Z,{z:ℂ|z∈C.U\K∧g z=w}.ncard=e:=by
    intro w hw
    have he:{z:ℂ|z∈C.U\K∧g z=w}={z:ℂ|z∈C.U∧g z=w}:=by
      ext z;constructor
      · rintro ⟨hz,H⟩;exact ⟨hz.1,H⟩
      · rintro ⟨hz,H⟩
        refine ⟨⟨hz,?_⟩,H⟩
        intro hzK
        exact hw.2 (H ▸ hGK hzK)
    rw[he]
    exact (hFib w hw).2
  have he:0<e:=by dsimp[e];split <;> omega
  have hFD:DifferentiableOn ℂ g C.U:=by fun_prop
  have hFn:∀z∈C.U\K,deriv g z≠0:=by
    intro z hz
    have hZ0:z≠0:=by
      intro he
      have hw:=MP hz
      rw[he,show g 0=0 by simp[g,zero_pow (Nat.ne_of_gt (by omega:0<d))]] at hw
      exact hCV _ hw ⟨1,⟨le_rfl,le_rfl⟩,criticalOrbit_one_of_pos (by omega:0<d) 0⟩
    rw [show g=(fun z:ℂ=>z^d) from rfl,(hasDerivAt_pow d z).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (pow_ne_zero _ hZ0)
  exact ⟨A₀,A₁,actual_global_return_ring_cover C.openU hK hK' A₀ A₁ hFD.continuousOn hGK
    (hFD.mono sdiff_subset) hFn MP hCov he hFib'⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
