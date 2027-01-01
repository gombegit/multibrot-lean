/- The precise number of periods needed to transport the fixed
external depth, and the degree-uniform logarithmic bound. -/
module
public import GeneralMultibrot.ActualCenterSatellitePassage
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open scoped Real
namespace GeneralMultibrot.ActualMotionQuasisymmetry
set_option maxHeartbeats 1300000

theorem actual_stage_depth_choice {d n k:ℕ}(hd:2≤d)(hn:0<n)(hk:2≤k)
    {s:ℝ}(hs:0≤s):
    ∃ J:ℕ,2≤J ∧ k≤J ∧ (J:ℝ)≤2*(2+(k:ℝ)+s/n) ∧
      (d:ℝ)^(-((J*n:ℕ):ℝ))*(d:ℝ)^(k*n)<(d:ℝ)^(-s) ∧
      (d:ℝ)^(-((J*(n*k):ℕ):ℝ))*(d:ℝ)^(k*n)<(d:ℝ)^(-s) ∧
      0<(d:ℝ)^(-s) ∧ (d:ℝ)^(-s)≤1:=by
  let J:=k+⌈s/(n:ℝ)⌉₊+2
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hkR:2≤(k:ℝ):=by exact_mod_cast hk
  have hdR:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  have hsn:0≤s/(n:ℝ):=div_nonneg hs hnR.le
  have hceil:s/(n:ℝ)≤⌈s/(n:ℝ)⌉₊:=Nat.le_ceil _
  have hceilU:(⌈s/(n:ℝ)⌉₊:ℝ)<s/(n:ℝ)+1:=Nat.ceil_lt_add_one hsn
  have hceilMul:s≤(⌈s/(n:ℝ)⌉₊:ℝ)*(n:ℝ):=(div_le_iff₀ hnR).1 hceil
  have hJ:k≤J:=by dsimp [J];omega
  have hJR:(J:ℝ)=(k:ℝ)+(⌈s/(n:ℝ)⌉₊:ℝ)+2:=by simp [J]
  have hJ1:(s+(k*n:ℕ)) < ((J*n:ℕ):ℝ):=by
    push_cast
    rw [hJR]
    nlinarith only [hceilMul,hnR]
  have hJ2:(s+(k*n:ℕ)) < ((J*(n*k):ℕ):ℝ):=by
    have hmul:J*n≤J*(n*k):=Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
    exact hJ1.trans_le (by exact_mod_cast hmul)
  have hPower {X:ℕ}(hX:s+(k*n:ℕ)<(X:ℝ)):
      (d:ℝ)^(-(X:ℝ))*(d:ℝ)^(k*n)<(d:ℝ)^(-s):=by
    rw [←Real.rpow_natCast,←Real.rpow_add (by linarith:0<(d:ℝ))]
    exact Real.rpow_lt_rpow_left_iff hdR |>.2 (by linarith)
  refine ⟨J,hk.trans hJ,hJ,by rw [hJR];linarith,hPower hJ1,hPower hJ2,
    Real.rpow_pos_of_pos (by linarith) _,Real.rpow_le_one_of_one_le_of_nonpos hdR.le (by linarith)⟩

end GeneralMultibrot.ActualMotionQuasisymmetry
