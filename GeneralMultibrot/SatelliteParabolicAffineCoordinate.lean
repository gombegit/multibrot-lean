/- Algebraic normal form of the degree-d critical Blaschke map
when the selected unit boundary fixed point has been rotated to 1. -/
module
public import GeneralMultibrot.SatelliteParabolicDiskBoundary
public import GeneralMultibrot.SatelliteRootModelDynamics
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped ComplexConjugate
open GeneralMultibrot.SatelliteTwoCoords GeneralMultibrot.ActualBasinBlaschke
namespace GeneralMultibrot.SatelliteParabolicDiskModel
set_option maxHeartbeats 1000000

lemma mob_fix_one_parameter {v η:ℂ}(hv:‖v‖<1)(hη:‖η‖=1)
    (hFix:m (-v) η=1) :
    η=(1-v)/(1-conj v) := by
  have hne:1-(conj v)≠0:=by
    intro h
    have h1:conj v=1:=by linear_combination -h
    have ht:=congrArg norm h1
    rw [norm_conj,norm_one] at ht
    linarith
  have hD:1-conj (-v)*η≠0:=by
    intro he
    have hh:conj (-v)*η=1:=by linear_combination -he
    have ht:=congrArg norm hh
    rw [norm_mul,norm_conj,norm_neg,hη,mul_one,norm_one] at ht
    linarith
  rw [m,div_eq_iff hD] at hFix
  symm
  rw [div_eq_iff hne]
  simp at hFix
  linear_combination -hFix

lemma cay_mob_fix_one {v η s:ℂ}(hv:‖v‖<1)(hη:‖η‖=1)
    (hFix:m (-v) η=1)(hs:s∈ball 0 1) :
    cay (m (-v) (η*s))=((cay v).im:ℂ)*cay s+(cay v).re := by
  have hvB:v∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 hv
  have hp:1-v≠0:=one_sub_ne hvB
  have hp':1-conj v≠0:=by
    intro he
    apply hp
    have hh:=congrArg (starRingEnd ℂ) he
    simpa using hh
  have hsD:1-s≠0:=one_sub_ne hs
  have hηs:η*s∈ball (0:ℂ) 1:=by
    rw [mem_ball_zero_iff,norm_mul,hη,one_mul]
    exact mem_ball_zero_iff.1 hs
  have hB:=m_maps (a:=-v) (by simpa using hv) hηs
  have hBD:=one_sub_ne hB
  have hD:1+conj v*(η*s)≠0:=by
    intro he
    have hh:conj v*(η*s)= -1:=eq_neg_of_add_eq_zero_right he
    have ht:‖conj v*(η*s)‖<1:=by
      rw [norm_mul,norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.1 hηs).le).trans_lt hv
    rw [hh,norm_neg,norm_one] at ht
    exact (lt_irrefl _) ht
  have hηEq:=mob_fix_one_parameter hv hη hFix
  have hcv:conj (cay v) = -I * (1+conj v)/(1-conj v):=by
    simp [cay,map_div₀,map_mul,map_add]
  let N:ℂ:=η*s+v
  let D:ℂ:=1+conj v*(η*s)
  have hD0:D≠0:=hD
  have hBN:m (-v) (η*s)=N/D:=by simp [m,N,D]
  have hB':1-N/D≠0:=hBN ▸ hBD
  have hDN:D-N≠0:=by
    intro he
    apply hB'
    have hND:N=D:=by linear_combination -he
    rw [hND,div_self hD0,sub_self]
  have hCayEq:cay (m (-v) (η*s))=I*(D+N)/(D-N):=by
    rw [hBN,cay,div_eq_div_iff hB' hDN]
    field_simp [hD0] <;> ring
  have hcay: cay (m (-v) (η*s))=(cay v-conj (cay v)*s)/(1-s):=by
    rw [hCayEq,div_eq_div_iff hDN hsD,hcv]
    unfold cay D N
    rw [hηEq]
    field_simp [hp,hp']
    ring
  rw [hcay,show cay s=I*(1+s)/(1-s) from rfl]
  have h1:((cay v).im:ℂ)*I+(cay v).re=cay v:=by
    apply Complex.ext <;> simp
  have h2:((cay v).im:ℂ)*I-(cay v).re= -conj (cay v):=by
    apply Complex.ext <;> simp
  field_simp [hsD]
  linear_combination -h1-s*h2

lemma cay_degree_power {d:ℕ}(hd:0<d){z:ℂ}(hz:z∈Hp) :
    cay (chi z^d)=rootHalfPlaneModel d z/(d:ℂ):=by
  have h1:=add_I_ne hz
  have h2: (d:ℂ)≠0:=by exact_mod_cast hd.ne'
  have hb:chi z^d∈ball (0:ℂ) 1:=by
    rw [mem_ball_zero_iff,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 (chi_mem hz)) hd.ne'
  have h3:=one_sub_ne hb
  have h4:(z+I)^d-(z-I)^d≠0:=by
    intro he
    apply h3
    unfold chi
    rw [div_pow,show (z-I)^d=(z+I)^d by linear_combination -he,div_self (pow_ne_zero _ h1),sub_self]
  unfold cay chi rootHalfPlaneModel
  rw [div_pow]
  field_simp [h1,h2,h4,pow_ne_zero _ h1]
  <;> ring

/-- The normalized critical Blaschke map has the exact generalized
half-plane form a G_d + β, with positive real a. -/
theorem normalized_blaschke_affine {d:ℕ}(hd:0<d){v η:ℂ}(hv:‖v‖<1)(hη:‖η‖=1)
    (hFix:m (-v) η=1) :
    ∃ a β:ℝ,0<a ∧ ∀ z∈Hp,cay (m (-v) (η*(chi z)^d))=
      (a:ℂ)*rootHalfPlaneModel d z+(β:ℂ) := by
  let a:ℝ:=(cay v).im/d
  have hvB:v∈ball (0:ℂ) 1:=mem_ball_zero_iff.2 hv
  have ha:0<a:=div_pos (cay_mem hvB) (by exact_mod_cast hd)
  refine ⟨a,(cay v).re,ha,fun z hz=>?_⟩
  have hzB:chi z^d∈ball (0:ℂ) 1:=by
    rw [mem_ball_zero_iff,norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 (chi_mem hz)) hd.ne'
  rw [cay_mob_fix_one hv hη hFix hzB,cay_degree_power hd hz]
  simp [a]
  ring

end GeneralMultibrot.SatelliteParabolicDiskModel
