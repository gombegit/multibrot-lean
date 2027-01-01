/- Exact one-sided degree-d periodic approximations of d-adic
internal directions, with their images near the prescribed side
of the vertex. Absolute angle representative never exceeds 1/2. -/
module
public import GeneralMultibrot.UnboundedActualPeriodicAngle
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Real
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.UnboundedActualPeriodicAngle
namespace GeneralMultibrot.UnboundedActualSideAngleApprox
set_option maxHeartbeats 1800000

lemma angle_centered {w:ℂ} (hw:‖w‖=1):
    ∃ α:ℝ,-(1/2:ℝ)≤α∧α<1/2∧phaseAngle α=w:=by
  obtain ⟨β,hβ⟩:=exists_real_angle hw
  let j:ℤ:=⌊β+1/2⌋
  let α:=β-(j:ℝ)
  have hL:=Int.floor_le (β+1/2)
  have hU:=Int.lt_floor_add_one (β+1/2)
  refine ⟨α,by dsimp [α,j];linarith,by dsimp [α,j];linarith,?_⟩
  change phaseAngle (β-(j:ℝ))=w
  have he:β-(j:ℝ)=β+((-j:ℤ):ℝ):=by push_cast;ring
  rw [he,phaseAngle_add_int,hβ]

theorem actual_right_side_angle_approx {d:ℕ} (hd:2≤d) (r:ℕ) {w:ℂ} (hw:w^(d^r)=1):
    ∃ α:ℝ,α∈Icc (-(1/2):ℝ) (1/2)∧phaseAngle α=w∧
      ∃ a b:ℕ→ℝ,Tendsto a atTop (𝓝 α)∧Tendsto b atTop (𝓝 0)∧
        ∀ i,a i∈Ioo (-(1/2):ℝ) (1/2)∧Per d (a i)∧b i∈Ioo (0:ℝ) 1∧phaseAngle (b i)=(phaseAngle (a i))^(d^r):=by
  have hPos:0<d^r:=pow_pos (by omega) _
  have hN:0<((d^r:ℕ):ℝ):=Nat.cast_pos.2 hPos
  obtain ⟨α,hαL,hαU,hα⟩:=angle_centered (Complex.norm_eq_one_of_pow_eq_one hw hPos.ne')
  let N:ℝ:=((d^r:ℕ):ℝ)
  let ε:ℕ→ℝ:=fun i=> (1/((i:ℝ)+1))/N
  have hε:∀ i,0<ε i:=by intro i;dsimp [ε,N];positivity
  have hεT:Tendsto ε atTop (𝓝 0):=by
    simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).div_const N
  have hεN:∀i,ε i≤1/N:=by
    intro i
    dsimp [ε]
    apply div_le_div_of_nonneg_right _ hN.le
    simpa only [div_one] using one_div_le_one_div_of_le (show (0:ℝ)<1 by norm_num) (show (1:ℝ)≤(i:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) i])
  obtain ⟨m,hm⟩:=phaseAngle_eq_iff.1 (show phaseAngle (N*α)=phaseAngle 0 by
    dsimp [N];rw [phaseAngle_pow,hα,hw,phaseAngle];simp)
  have hChoice:∀ i:ℕ,∃ z∈Ioo α (α+min (1/2-α) (ε i)),Per d z:=
    fun i=>per_right hd α (lt_min (by linarith) (hε i))
  choose a ha hPer using hChoice
  let b:ℕ→ℝ:=fun i=>N*(a i-α)
  have hDist:∀i,dist (a i) α<ε i:=by
    intro i
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.2 (ha i).1.le)]
    have hu:=(ha i).2
    linarith [show min (1/2-α) (ε i)≤ε i from min_le_right _ _]
  have haT:Tendsto a atTop (𝓝 α):=by
    apply Metric.tendsto_nhds.2
    intro e he
    filter_upwards [hεT.eventually_lt_const he] with i hi
    exact (hDist i).trans hi
  have hbT:Tendsto b atTop (𝓝 0):=by
    have hh:=(haT.sub_const α).const_mul N
    simpa [b] using hh
  refine ⟨α,⟨hαL,hαU.le⟩,hα,a,b,haT,hbT,?_⟩
  intro i
  have hLo:-(1/2:ℝ)<a i:=hαL.trans_lt (ha i).1
  have hHi:a i<1/2:=by linarith [(ha i).2,show min (1/2-α) (ε i)≤1/2-α from min_le_left _ _]
  have hbL:0<b i:=mul_pos hN (sub_pos.2 (ha i).1)
  have hbU:b i<1:=by
    have hbI:ε i≤1/N:=hεN i
    have hαI:a i-α<ε i:=by linarith [(ha i).2,show min (1/2-α) (ε i)≤ε i from min_le_right _ _]
    dsimp [b]
    calc _ < N*(1/N):=mul_lt_mul_of_pos_left (hαI.trans_le hbI) hN
      _ = 1:=mul_div_cancel₀ _ hN.ne'
  refine ⟨⟨hLo,hHi⟩,hPer i,⟨hbL,hbU⟩,?_⟩
  have he:b i=N*a i+((-m:ℤ):ℝ):=by dsimp [b];push_cast;linarith
  rw [he,phaseAngle_add_int]
  exact phaseAngle_pow _ _

theorem actual_left_side_angle_approx {d:ℕ} (hd:2≤d) (r:ℕ) {w:ℂ} (hw:w^(d^r)=1):
    ∃ α:ℝ,α∈Icc (-(1/2):ℝ) (1/2)∧phaseAngle α=w∧
      ∃ a b:ℕ→ℝ,Tendsto a atTop (𝓝 α)∧Tendsto b atTop (𝓝 1)∧
        ∀ i,a i∈Ioo (-(1/2):ℝ) (1/2)∧Per d (a i)∧b i∈Ioo (0:ℝ) 1∧phaseAngle (b i)=(phaseAngle (a i))^(d^r):=by
  have hW:w⁻¹^(d^r)=1:=by rw [inv_pow,hw,inv_one]
  obtain ⟨α,hα,hαW,a,b,ha,hb,h⟩:=actual_right_side_angle_approx hd r hW
  let a':ℕ→ℝ:=fun i=>-a i
  let b':ℕ→ℝ:=fun i=>1-b i
  refine ⟨-α,⟨by linarith [hα.2],by linarith [hα.1]⟩,by rw [phaseAngle_neg,hαW,inv_inv],
    a',b',ha.neg,by simpa [b'] using hb.const_sub 1,?_⟩
  intro i
  obtain ⟨haI,hP,hbI,he⟩:=h i
  refine ⟨⟨by dsimp [a'];linarith [haI.2],by dsimp [a'];linarith [haI.1]⟩,per_neg hP,
    ⟨by dsimp [b'];linarith [hbI.2],by dsimp [b'];linarith [hbI.1]⟩,?_⟩
  have he':b' i=-(b i)+((1:ℤ):ℝ):=by simp [b'];ring
  rw [he',phaseAngle_add_int,phaseAngle_neg,he,show a' i=-a i from rfl,phaseAngle_neg,inv_pow]

end GeneralMultibrot.UnboundedActualSideAngleApprox
