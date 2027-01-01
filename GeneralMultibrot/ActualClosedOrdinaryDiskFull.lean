/- The complement of the true closed ordinary disk is the genuine
image of the connected exterior round region. -/
module
public import GeneralMultibrot.ActualExtraPreimageOutsideChildren
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot
open GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)
namespace GeneralMultibrot.ActualCircleEnergySeparation

theorem actual_closed_ordinary_disk_full {K:Set ℂ}{φ θ:ℂ→ℂ}
    (E:ExteriorPair K φ θ){R:ℝ}(hR:1<R):
    IsPreconnected (closedOrdinaryDisk K θ R)ᶜ:=by
  let A:Set ℂ:={w|R<‖w‖}
  have hAe:A⊆exterior:=fun w hw=>hR.trans hw
  have hEq:(closedOrdinaryDisk K θ R)ᶜ=φ '' A:=by
    ext z;constructor
    · intro hz
      have hK:z∉K:=by intro H;exact hz (by change ordinaryNorm K θ z≤R;rw [ordinaryNorm,if_pos H];exact hR.le)
      have hN:R<‖θ z‖:=by
        by_contra! H;exact hz (by change ordinaryNorm K θ z≤R;rw [ordinaryNorm,if_neg hK];exact H)
      exact ⟨θ z,hN,E.right z hK⟩
    · rintro ⟨w,hw,rfl⟩ hz
      have hK:=E.phi_maps (hAe hw)
      change ordinaryNorm K θ (φ w)≤R at hz
      rw [ordinaryNorm,if_neg hK,E.left w (hAe hw)] at hz
      exact (not_lt_of_ge hz) hw
  let S:Set (ℝ × ℂ):=Ioi R ×ˢ sphere 0 1
  let g:ℝ × ℂ→ℂ:=fun t=>(t.1:ℂ)*t.2
  have hS:IsPreconnected S:=isPreconnected_Ioi.prod
    (isPreconnected_sphere (by rw [Complex.rank_real_complex];norm_num) 0 1)
  have hg:Continuous g:=(Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd
  have hAeq:g '' S=A:=by
    ext w;constructor
    · rintro ⟨⟨r,u⟩,h,rfl⟩
      change R<‖(r:ℂ)*u‖
      rw [norm_mul,norm_real,Real.norm_of_nonneg (zero_le_one.trans (hR.le.trans h.1.le)),
        mem_sphere_zero_iff_norm.1 h.2,mul_one]
      exact h.1
    · intro hw
      have hn:0<‖w‖:=one_pos.trans (hR.trans hw)
      refine ⟨⟨‖w‖,w/(‖w‖:ℂ)⟩,⟨hw,?_⟩,?_⟩
      · rw [mem_sphere_zero_iff_norm,norm_div,norm_real,Real.norm_of_nonneg hn.le,div_self hn.ne']
      · dsimp[g];field_simp [ofReal_ne_zero.2 hn.ne']
  rw [hEq]
  exact (hAeq ▸ hS.image g hg.continuousOn).image _ (E.phi_diff.continuousOn.mono hAe)

end GeneralMultibrot.ActualCircleEnergySeparation
