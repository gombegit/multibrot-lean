/- The actual closed ordinary equipotential disk is a compact
connected full continuum, without a Carathéodory extension assumption. -/
module
public import GeneralMultibrot.ActualRoundNestedDiskInclusion
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Real
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualCircleEnergySeparation

def closedOrdinaryDisk (K:Set ℂ)(θ:ℂ→ℂ)(R:ℝ):Set ℂ:={z|ordinaryNorm K θ z≤R}

theorem actual_closed_ordinary_disk {K:Set ℂ}{φ θ:ℂ→ℂ}
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKn:K.Nonempty)
    (E:ExteriorPair K φ θ){R:ℝ}(hR:1<R):
    IsCompact (closedOrdinaryDisk K θ R)∧IsPreconnected (closedOrdinaryDisk K θ R)∧
    K⊆closedOrdinaryDisk K θ R:=by
  let D:=closedOrdinaryDisk K θ R
  let A:Set ℂ:={w|1<‖w‖∧‖w‖≤R}
  let S:Set (ℝ × ℂ):=Ioc 1 R ×ˢ sphere 0 1
  let g:ℝ × ℂ→ℂ:=fun t=>(t.1:ℂ)*t.2
  have hS:IsPreconnected S:=isPreconnected_Ioc.prod
    (isPreconnected_sphere (by rw [Complex.rank_real_complex];norm_num) 0 1)
  have hg:Continuous g:=(Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd
  have hAeq:g '' S=A:=by
    ext w
    constructor
    · rintro ⟨⟨r,u⟩,h,rfl⟩
      change 1<‖(r:ℂ)*u‖ ∧ ‖(r:ℂ)*u‖≤R
      rw [norm_mul,norm_real,Real.norm_of_nonneg (zero_le_one.trans h.1.1.le),
        mem_sphere_zero_iff_norm.1 h.2,mul_one]
      exact h.1
    · intro hw
      have hn:0<‖w‖:=one_pos.trans hw.1
      refine ⟨⟨‖w‖,w/(‖w‖:ℂ)⟩,⟨hw,?_⟩,?_⟩
      · rw [mem_sphere_zero_iff_norm,norm_div,norm_real,Real.norm_of_nonneg hn.le,div_self hn.ne']
      · dsimp [g];field_simp [ofReal_ne_zero.2 hn.ne']
  have hAcon:IsPreconnected A:=hAeq ▸ hS.image g hg.continuousOn
  have hAe:A⊆exterior:=fun w hw=>hw.1
  have hCcon:IsPreconnected (closure (φ '' A)):=(hAcon.image φ (E.phi_diff.continuousOn.mono hAe)).closure
  have hDcl:IsClosed D:=isClosed_le (ordinaryNorm_continuous hK E) continuous_const
  have hDbd:IsBounded D:=ordinaryNorm_closed_sublevel_bounded hK E hKn.choose_spec hR.le
  have hKD:K⊆D:=by
    intro z hz
    change ordinaryNorm K θ z≤R
    rw [ordinaryNorm,if_pos hz];exact hR.le
  have hAD:φ '' A⊆D:=by
    rintro z ⟨w,hw,rfl⟩
    change ordinaryNorm K θ (φ w)≤R
    rw [ordinaryNorm,if_neg (E.phi_maps hw.1),E.left w hw.1]
    exact hw.2
  have hDEx:D⊆K∪φ '' A:=by
    intro z hz
    by_cases h:z∈K
    · exact Or.inl h
    · exact Or.inr ⟨θ z,⟨E.theta_maps h,by simpa [D,closedOrdinaryDisk,ordinaryNorm,h] using hz⟩,E.right z h⟩
  have hDeq:D=K∪closure (φ '' A):=
    subset_antisymm (hDEx.trans (union_subset_union_right _ subset_closure))
      (union_subset hKD (closure_minimal hAD hDcl))
  have hMeet:(K∩closure (φ '' A)).Nonempty:=by
    by_contra h
    have hKO:K⊆(closure (φ '' A))ᶜ:=fun z hz H=>h ⟨z,hz,H⟩
    obtain ⟨s,hs,hO⟩:=E.low isClosed_closure.isOpen_compl hKO
    let w:ℂ:=((min R (Real.exp s)+1)/2:ℝ)
    have hm:1<min R (Real.exp s):=lt_min hR (Real.one_lt_exp_iff.2 hs)
    have hwN:‖w‖=(min R (Real.exp s)+1)/2:=by
      dsimp[w];rw [norm_real,Real.norm_of_nonneg (by linarith)]
    have hw:w∈A:=by
      change 1<‖w‖∧‖w‖≤R
      rw [hwN]
      exact ⟨by linarith,by linarith [min_le_left R (Real.exp s)]⟩
    have ht:‖w‖<Real.exp s:=by rw [hwN];linarith [min_le_right R (Real.exp s)]
    exact hO w (hAe hw) ht (subset_closure (mem_image_of_mem φ hw))
  refine ⟨isCompact_of_isClosed_isBounded hDcl hDbd,?_,hKD⟩
  change IsPreconnected D
  rw [hDeq]
  obtain ⟨z,hzK,hzC⟩:=hMeet
  exact hKc.union z hzK hzC hCcon

end GeneralMultibrot.ActualCircleEnergySeparation
