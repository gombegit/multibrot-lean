/- A compact connected set of physical energy capacity bounded
inside a genuine Riemann disk is confined to a fixed inner radius.
This directly handles the entire ordinary inner collar. -/
module
public import GeneralMultibrot.ActualDiskCutEnergyTransport
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function MeasureTheory Bornology
open scoped Real ENNReal ContDiff
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalGauss
open GeneralMultibrot.ActualReturnDiskNormalForm
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_unit_disk_compl_preconnected:IsPreconnected (ball (0:ℂ) 1)ᶜ:=by
  let S:Set (ℝ × ℂ):=Ici 1 ×ˢ sphere 0 1
  let g:ℝ × ℂ→ℂ:=fun t=>(t.1:ℂ)*t.2
  have hS:IsPreconnected S:=isPreconnected_Ici.prod
    (isPreconnected_sphere (by rw [Complex.rank_real_complex];norm_num) 0 1)
  have hg:Continuous g:=(Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd
  have he:g '' S=(ball (0:ℂ) 1)ᶜ:=by
    ext w
    constructor
    · rintro ⟨⟨r,u⟩,h,rfl⟩
      rw [mem_compl_iff,mem_ball_zero_iff]
      change ¬‖(r:ℂ)*u‖<1
      rw [norm_mul,norm_real,Real.norm_of_nonneg (zero_le_one.trans h.1),
        mem_sphere_zero_iff_norm.1 h.2,mul_one]
      exact not_lt.2 h.1
    · intro hw
      have hwN:1≤‖w‖:=not_lt.1 (fun H=>hw (mem_ball_zero_iff.2 H))
      have hn:0<‖w‖:=one_pos.trans_le hwN
      refine ⟨⟨‖w‖,w/(‖w‖:ℂ)⟩,⟨hwN,?_⟩,?_⟩
      · rw [mem_sphere_zero_iff_norm,norm_div,norm_real,Real.norm_of_nonneg hn.le,div_self hn.ne']
      · dsimp[g];field_simp [ofReal_ne_zero.2 hn.ne']
  rw [←he];exact hS.image _ hg.continuousOn

theorem actual_disk_cutoff_compact_radius {U A B:Set ℂ}{p:ℂ}
    (C:DiskCoordinates U p)(hA:IsCompact A)(hAU:A⊆U)
    (hB:IsPreconnected B)(hBU:B⊆U)(hp:p∈B)
    {v:ℂ→ℝ}(hv:ContDiff ℝ 1 v)(hSupp:Function.support v⊆A)
    (hOne:∀z∈B,v z=1){E:ℝ}(hE:0≤E)
    (hEnergy:(∫⁻z,ENNReal.ofReal (‖W v z‖^2))≤ENNReal.ofReal E):
    ∀z∈B,‖C.ψ z‖≤1/(1+Real.exp (-(2*π*E+1))):=by
  let u:=diskTransportCut C v
  let K:=C.ψ '' B
  have hu:ContDiff ℝ 1 u:=diskTransportCut_contDiff C hA hAU hv hSupp
  have hK:IsPreconnected K:=hB.image _ (C.ψd.continuousOn.mono hBU)
  have h0:(0:ℂ)∈K:=⟨p,hp,C.ψ0⟩
  have h1:∀w∈K,u w=1:=by
    rintro w ⟨z,hz,rfl⟩
    change diskTransportCut C v (C.ψ z)=1
    rw [diskTransportCut,if_pos (C.ψb.mapsTo (hBU hz)),C.left z (hBU hz)]
    exact hOne z hz
  have hZero:∀w∉ball (0:ℂ) 1,u w=0:=fun w hw=>if_neg hw
  have hEn: (∫⁻w,ENNReal.ofReal (‖W u w‖^2))≤ENNReal.ofReal E:=
    (actual_disk_transport_cut_energy C hA hAU hv hSupp).trans hEnergy
  let δ:=Real.exp (-(2*π*E+1))
  have hδ:0<δ:=Real.exp_pos _
  intro z hz
  let w:=C.ψ z
  have hwK:w∈K:=⟨z,hz,rfl⟩
  have hwN:‖w‖<1:=mem_ball_zero_iff.1 (C.ψb.mapsTo (hBU hz))
  by_cases hw0:w=0
  · change ‖w‖≤1/(1+δ);rw [hw0,norm_zero];positivity
  · have hn:0<‖w‖:=norm_pos_iff.2 hw0
    let q:=w/(‖w‖:ℂ)
    have hq:‖q‖=1:=by simp [q,norm_div,abs_of_pos hn,hn.ne']
    have hqo:q∉ball (0:ℂ) 1:=by
      intro H;have H':=mem_ball_zero_iff.1 H;rw [hq] at H';exact (lt_irrefl _ H')
    have hD:dist w q=1-‖w‖:=by
      rw [dist_comm,dist_eq_norm,show q-w=((1-‖w‖:ℝ):ℂ)*q by
        dsimp [q];push_cast;field_simp [ofReal_ne_zero.2 hn.ne'],
        norm_mul,norm_real,Real.norm_of_nonneg (sub_nonneg.2 hwN.le),hq,mul_one]
    have H:=actual_smooth_metric_separation hK actual_unit_disk_compl_preconnected isBounded_ball
      hu h1 hZero hE hEn hwK h0 hqo
    rw [dist_zero_right,hD] at H
    change ‖w‖≤1/(1+δ)
    apply (le_div_iff₀ (by positivity : 0<1+δ)).2
    dsimp[δ];nlinarith [H]

theorem actual_ordinary_inner_disk_coordinate_radius {K:Set ℂ}{φ θ:ℂ→ℂ}
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKn:K.Nonempty)(E:ExteriorPair K φ θ)
    {p:ℂ}(hp:p∈K){r R S L:ℝ}(hr:1<r)(hrR:r<R)(hRS:R<S)
    (hrSq:r^2≤(R^2+1)/2)
    (hL0:0≤L)(hL:∀x:ℝ,‖deriv Real.smoothTransition x‖≤L)
    (C:DiskCoordinates (roundInside K θ S) p):
    ∀z∈closedOrdinaryDisk K θ r,
      ‖C.ψ z‖≤1/(1+Real.exp (-(2*π*roundEnergyBound R L+1))):=by
  let A:=closedOrdinaryDisk K θ R
  let B:=closedOrdinaryDisk K θ r
  let U:=roundInside K θ S
  let v:=roundPhysicalCut K θ R
  have hR:1<R:=hr.trans hrR
  have hS:1<S:=hR.trans hRS
  have hA:=actual_closed_ordinary_disk hK hKc hKn E hR
  have hB:=actual_closed_ordinary_disk hK hKc hKn E hr
  have hAU:A⊆U:=by
    change A⊆roundInside K θ S
    rw [ordinaryNorm_roundInside_eq hS]
    intro z hz;exact (show ordinaryNorm K θ z≤R from hz).trans_lt hRS
  have hBU:B⊆U:=by
    change B⊆roundInside K θ S
    rw [ordinaryNorm_roundInside_eq hS]
    intro z hz;exact (show ordinaryNorm K θ z≤r from hz).trans_lt (hrR.trans hRS)
  have hSupp:Function.support v⊆A:=by
    intro z hz
    by_contra h
    exact hz (actual_round_physical_cut_zero hR
      (fun H=>h (by rw [ordinaryNorm_roundInside_eq hR] at H;exact (show ordinaryNorm K θ z<R from H).le)))
  have hOne:∀z∈B,v z=1:=by
    intro z hz
    by_cases hk:z∈K
    · exact if_pos hk
    · change roundPhysicalCut K θ R z=1
      rw [roundPhysicalCut,if_neg hk]
      apply roundStep_one hR
      have hN:‖θ z‖≤r:=by simpa [B,closedOrdinaryDisk,ordinaryNorm,hk] using hz
      exact (pow_le_pow_left₀ (norm_nonneg _) hN 2).trans hrSq
  exact actual_disk_cutoff_compact_radius C hA.1 hAU hB.2.1 hBU (hB.2.2 hp)
    (actual_round_physical_cut_contDiff hK E hR) hSupp hOne
    (by unfold roundEnergyBound;positivity) (actual_round_physical_cut_energy hK E hR hL0 hL)

end GeneralMultibrot.ActualCircleEnergySeparation
