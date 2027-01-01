/- The genuine hard-record denominator q = floor(Q^(θ/2)) dominates
all squared logarithmic record scales uniformly, and remains ≤Q. -/
module
public import GeneralMultibrot.UnboundedSiblingM6
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
namespace GeneralMultibrot.ActualSibling21
open SatelliteChains (UU)
set_option maxHeartbeats 1000000

theorem actual_record_sibling_cutoff {θ:ℝ}(hθ:0<θ)(hθ1:θ<1)(N:ℕ)(K:ℝ)(hK:0≤K):
    ∃ Q₀:ℕ,∀ Q:ℕ,Q₀≤Q→
      let q:=⌊(Q:ℝ)^(θ/2)⌋₊
      2≤Q∧max 2 N≤q∧q≤Q∧K*UU Q≤q:=by
  letI : UnboundedCuspTheory.CuspDegree := ⟨2,by norm_num⟩
  have hb:0<θ/2:=by positivity
  have hpow:Tendsto (fun Q:ℕ=>(Q:ℝ)^(θ/2)) atTop atTop:=(tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  have hfloor:Tendsto (fun Q:ℕ=>⌊(Q:ℝ)^(θ/2)⌋₊) atTop atTop:=tendsto_nat_floor_atTop.comp hpow
  have hr:Tendsto (fun Q:ℕ=>UU Q/(Q:ℝ)^(θ/2)) atTop (𝓝 0):=SibP.UU_ratio hb |>.comp tendsto_natCast_atTop_atTop
  have hr':Tendsto (fun Q:ℕ=>K*(UU Q/(Q:ℝ)^(θ/2))) atTop (𝓝 0):=by simpa using hr.const_mul K
  have he1:∀ᶠ Q:ℕ in atTop,K*(UU Q/(Q:ℝ)^(θ/2))<1/2:=hr'.eventually_lt_const (by norm_num)
  have he2:∀ᶠ Q:ℕ in atTop,2≤(Q:ℝ)^(θ/2):=hpow.eventually_ge_atTop 2
  have he3:∀ᶠ Q:ℕ in atTop,max 2 N≤⌊(Q:ℝ)^(θ/2)⌋₊:=hfloor.eventually_ge_atTop _
  have he:∀ᶠ Q:ℕ in atTop,2≤Q∧max 2 N≤⌊(Q:ℝ)^(θ/2)⌋₊∧⌊(Q:ℝ)^(θ/2)⌋₊≤Q∧K*UU Q≤(⌊(Q:ℝ)^(θ/2)⌋₊:ℕ):=by
    filter_upwards [eventually_ge_atTop (2:ℕ),he1,he2,he3] with Q hQ h1 h2 h3
    refine ⟨hQ,h3,?_,?_⟩
    · have hQ1:1≤(Q:ℝ):=by exact_mod_cast (show 1≤Q by omega)
      have hPow:(Q:ℝ)^(θ/2)≤(Q:ℝ):=calc
        (Q:ℝ)^(θ/2)≤(Q:ℝ)^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
        _=(Q:ℝ):=Real.rpow_one _
      have hF:=Nat.floor_le (show 0≤(Q:ℝ)^(θ/2) by positivity)
      exact_mod_cast hF.trans hPow
    · have h0:0<(Q:ℝ)^(θ/2):=by linarith
      have h1':K*UU Q<(Q:ℝ)^(θ/2)/2:=by
        rw [←mul_div_assoc,div_lt_iff₀ h0] at h1
        nlinarith
      have hF:=Nat.lt_floor_add_one ((Q:ℝ)^(θ/2))
      linarith
  exact eventually_atTop.1 he

end GeneralMultibrot.ActualSibling21
