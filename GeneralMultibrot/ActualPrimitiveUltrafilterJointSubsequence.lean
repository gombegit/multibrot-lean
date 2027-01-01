/- Countable diagonal extraction of a genuine joint ultrafilter
limit, in BOTH directions, on the plane. The ultrafilter need not
be countably generated. Compact tubes and a countable exhaustion
of physical disks suffice. -/
module
public import GeneralMultibrot.ActualPrimitiveMatingJointLimits
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualPrimitiveMatingJointLimits
namespace GeneralMultibrot.ActualPrimitiveUltrafilterJointSubsequence
set_option autoImplicit false
set_option maxHeartbeats 4500000

theorem actual_ultrafilter_joint_subsequence
    (l:Ultrafilter ℕ)(hl:(l:Filter ℕ)≤atTop)
    {J:ℕ→ℂ≃ₜℂ}{G:ℂ≃ₜℂ}
    (hJ:∀z:ℂ,Tendsto (fun u:ℕ × ℂ=>J u.1 u.2) ((l : Filter ℕ) ×ˢ 𝓝 z) (𝓝 (G z)))
    (hI:∀z:ℂ,Tendsto (fun u:ℕ × ℂ=>(J u.1).symm u.2) ((l : Filter ℕ) ×ˢ 𝓝 z) (𝓝 (G.symm z))):
    ∃φ:ℕ→ℕ,StrictMono φ∧
      (∀z,Joint (fun j=>⇑(J (φ j))) G z)∧
      ∀z,Joint (fun j=>⇑((J (φ j)).symm)) G.symm z:=by
  let C (n:ℕ):Set ℂ:=closedBall 0 (n+1:ℝ)
  let ε(n:ℕ):ℝ:=1/(n+1:ℝ)
  let P(n j:ℕ):Prop:=∀w∈C n,dist (J j w) (G w)<ε n∧
    dist ((J j).symm w) (G.symm w)<ε n
  have hP(n:ℕ):∀ᶠ j in (l:Filter ℕ),P n j:=by
    have hC:IsCompact (C n):=isCompact_closedBall _ _
    suffices hall : ∀ᶠ u : ℕ × ℂ in ((l : Filter ℕ) ×ˢ 𝓝ˢ (C n)),
        dist (J u.1 u.2) (G u.2)<ε n ∧ dist ((J u.1).symm u.2) (G.symm u.2)<ε n from
      hall.curry.mono fun j h => h.self_of_nhdsSet
    rw [hC.prod_nhdsSet_eq_biSup]
    simp only [eventually_iSup]
    intro z hz
    have hg:Tendsto (fun u:ℕ × ℂ=>G u.2) ((l : Filter ℕ) ×ˢ 𝓝 z) (𝓝 (G z)):=
      (G.continuous.tendsto z).comp tendsto_snd
    have hi:Tendsto (fun u:ℕ × ℂ=>G.symm u.2) ((l : Filter ℕ) ×ˢ 𝓝 z) (𝓝 (G.symm z)):=
      (G.symm.continuous.tendsto z).comp tendsto_snd
    have hD:Tendsto (fun u:ℕ × ℂ=>dist (J u.1 u.2) (G u.2)) ((l : Filter ℕ) ×ˢ 𝓝 z) (𝓝 0):=by
      simpa using (hJ z).dist hg
    have hDI:Tendsto (fun u:ℕ × ℂ=>dist ((J u.1).symm u.2) (G.symm u.2)) ((l : Filter ℕ) ×ˢ 𝓝 z) (𝓝 0):=by
      simpa using (hI z).dist hi
    exact (hD.eventually_mem (Iio_mem_nhds (show 0 < ε n by dsimp[ε];positivity))).and
      (hDI.eventually_mem (Iio_mem_nhds (show 0 < ε n by dsimp[ε];positivity)))
  have hChoose(n m:ℕ):∃j,m<j∧P n j:=by
    have he:∀ᶠ j in (l:Filter ℕ),m<j:=hl (eventually_gt_atTop m)
    exact (he.and (hP n)).exists
  choose a ha using hChoose
  let φ:ℕ→ℕ:=fun n=>Nat.rec (a 0 0) (fun n j=>a (n+1) j) n
  have hφP(n:ℕ):P n (φ n):=by
    cases n with
    | zero=>exact (ha 0 0).2
    | succ n=>exact (ha (n+1) (φ n)).2
  have hφ:StrictMono φ:=strictMono_nat_of_lt_succ (fun n=>(ha (n+1) (φ n)).1)
  have hε:Tendsto ε atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hConv(n:ℕ):
      TendstoUniformlyOn (fun j=>⇑(J (φ j))) G atTop (C n)∧
      TendstoUniformlyOn (fun j=>⇑((J (φ j)).symm)) G.symm atTop (C n):=by
    constructor <;> rw[Metric.tendstoUniformlyOn_iff]
    · intro δ hδ
      have hδ':∀ᶠ j in atTop,ε j<δ:=hε.eventually_mem (Iio_mem_nhds hδ)
      filter_upwards[eventually_ge_atTop n,hδ'] with j hj hδj w hw
      have hSub:C n⊆C j:=closedBall_subset_closedBall (by exact_mod_cast Nat.succ_le_succ hj)
      simpa [dist_comm] using (hφP j w (hSub hw)).1.trans hδj
    · intro δ hδ
      have hδ':∀ᶠ j in atTop,ε j<δ:=hε.eventually_mem (Iio_mem_nhds hδ)
      filter_upwards[eventually_ge_atTop n,hδ'] with j hj hδj w hw
      have hSub:C n⊆C j:=closedBall_subset_closedBall (by exact_mod_cast Nat.succ_le_succ hj)
      simpa [dist_comm] using (hφP j w (hSub hw)).2.trans hδj
  have hJoint {F:ℕ→ℂ→ℂ}{A:ℂ→ℂ}(hA:Continuous A)
      (hF:∀n,TendstoUniformlyOn F A atTop (C n)):∀z,Joint F A z:=by
    apply (actual_joint_iff_local hA).1
    rw[Metric.tendstoLocallyUniformly_iff]
    intro δ hδ z
    obtain ⟨n,hn⟩:=exists_nat_gt ‖z‖
    have hz:‖z‖<(n+1:ℝ):=hn.trans (by linarith)
    have hNb:C n∈𝓝 z:=closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 hz)
    exact ⟨C n,hNb,Metric.tendstoUniformlyOn_iff.1 (hF n) δ hδ⟩
  exact ⟨φ,hφ,hJoint G.continuous (fun n=>(hConv n).1),
    hJoint G.symm.continuous (fun n=>(hConv n).2)⟩
end GeneralMultibrot.ActualPrimitiveUltrafilterJointSubsequence
