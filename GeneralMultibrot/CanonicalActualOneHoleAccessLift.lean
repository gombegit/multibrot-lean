/-
Private general-degree Multibrot. For an actual one-hole strip
whose full fibers are exactly integer turns, ANY continued lift of
a physical landed access has a true finite lower ideal endpoint in
that strip. A local reflected ordinary inverse lifts the physical
germ; injectivity on a small strip box makes that germ continuous;
the true integer difference from the continued lift is constant.
This is needed in AL6.3's coarse peripheral prefix and genuine
vertical marks inside a single-hole neighborhood, without choosing
an arbitrary compatible-looking deck.
-/
module
public import GeneralMultibrot.CanonicalActualMarkRayCoverTransport
public import GeneralMultibrot.CanonicalSingleHoleFibers
public import GeneralMultibrot.PrimitiveAccessExhaustion

@[expose] public section
open Set Filter Topology Metric Complex Function
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S isOpen_S)
open GeneralMultibrot.CanonicalIdeal
set_option maxHeartbeats 1800000

/-- Genuine actual finite lower limit of a continued one-hole lift.
The physical phase and full integer fibers determine the correct
real translate, rather than assuming the lift already comes with
an ideal endpoint. -/
theorem actual_one_hole_access_lift_lower_limit {K Y : Set ℂ} {φ θ P : ℂ→ℂ} {h : ℝ}
    {N : Filter ℂ} (E : ExteriorPair K φ θ) (hYK : Y⊆Kᶜ)
    (A : AF Y N P h) (R : ReflectedOrdinaryEnd θ P h)
    (hFib : ∀ z∈S h,∀ w∈S h,P z=P w→∃ n : ℤ,w=z+n)
    {γ ζ : ℝ→ℂ} (hγc : ContinuousOn γ (Ioo 0 1))
    (hζc : ContinuousOn ζ (Ioo 0 1)) (hζS : MapsTo ζ (Ioo 0 1) (S h))
    (hζP : ∀ t∈Ioo 0 1,P (ζ t)=γ t)
    {q : ℂ} (hq : ‖q‖=1) (hPhase : Tendsto (θ∘γ) (𝓝[>] (0:ℝ)) (𝓝 q)) :
    ∃ x : ℝ,R.axisPhase x=q ∧ Tendsto ζ (𝓝[>] (0:ℝ)) (𝓝[S h] (x:ℂ)) := by
  obtain ⟨x,hx⟩ := R.axisPhase_onto_sphere hq
  have hγ : ∀ᶠ t : ℝ in 𝓝[>] 0,γ t∈Y := by
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    rw [←hζP t ht]
    exact A.maps (hζS ht)
  obtain ⟨g,hg,hgP⟩ := actual_physical_approach_lifts_to_mark E hYK A R x hγ
    (hx.symm ▸ hPhase)
  obtain ⟨ε,hε,hInj⟩ := A.inj
  let r := min ε h/2
  have hmin : 0<min ε h := lt_min hε A.h_pos
  have hr : 0<r := half_pos hmin
  have hrε : r<ε := (half_lt_self hmin).trans_le (min_le_left _ _)
  have hrh : r<h := (half_lt_self hmin).trans_le (min_le_right _ _)
  let B : Set ℂ := {z|z.re∈Ioo (x-1/3) (x+1/3)∧z.im∈Ioo 0 r}
  have hBo : IsOpen B := (isOpen_Ioo.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)
  have hBS : B⊆S h := fun z hz=>⟨hz.2.1,hz.2.2.trans hrh⟩
  have hPi : InjOn P B := by
    intro z hz w hw he
    obtain ⟨n,hn⟩ := hInj z (hBS hz) w (hBS hw)
      (hz.2.2.trans hrε) (hw.2.2.trans hrε) he
    have hn' : w.re=z.re+(n:ℝ) := by simpa using congrArg Complex.re hn
    have h₁ : (-1:ℝ)<(n:ℝ) := by linarith [hz.1.2,hw.1.1]
    have h₂ : (n:ℝ)<1 := by linarith [hz.1.1,hw.1.2]
    have h₁' : -1<n := by exact_mod_cast h₁
    have h₂' : n<1 := by exact_mod_cast h₂
    have h0 : n=0 := by omega
    simpa [h0] using hn.symm
  have hEv : ∀ᶠ t : ℝ in 𝓝[>] 0,g t∈B := by
    have h0 := hg.mono_right nhdsWithin_le_nhds
    have hRe : Ioo (x-1/3) (x+1/3)∈𝓝 ((x:ℂ).re) := Ioo_mem_nhds (by simp) (by simp)
    have hIm : Iio r∈𝓝 ((x:ℂ).im) := by simp [Iio_mem_nhds hr]
    filter_upwards [(continuous_re.tendsto _).comp h0 |>.eventually hRe,
      (continuous_im.tendsto _).comp h0 |>.eventually hIm,hg.eventually self_mem_nhdsWithin] with t ha hb hc
    exact ⟨ha,hc.1,hb⟩
  -- Select a genuine small positive interval on which both low box
  -- membership and physical projection equality hold.
  obtain ⟨W,hW,hWsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hEv.and hgP)
  obtain ⟨η,hη,hηW⟩ := Metric.mem_nhds_iff.mp hW
  let δ := min η 1
  have hδ : 0<δ := lt_min hη one_pos
  let D := Ioo (0:ℝ) δ
  have hD1 : D⊆Ioo (0:ℝ) 1 := fun t ht=>⟨ht.1,ht.2.trans_le (min_le_right _ _)⟩
  have hGood : ∀ t∈D,g t∈B∧P (g t)=γ t := by
    intro t ht
    have he : t∈ball (0:ℝ) η := by
      apply mem_ball.mpr
      rw [Real.dist_eq,sub_zero,abs_of_pos ht.1]
      exact ht.2.trans_le (min_le_left _ _)
    exact hWsub ⟨hηW he,ht.1⟩
  obtain ⟨hQ,Qd⟩ := GeneralMultibrot.CanonicalQuadCore.inv_holo hBo (A.diff.mono hBS) hPi
  let Q := invFunOn P B
  have hgC : ContinuousOn g D := by
    refine (Qd.continuousOn.comp (hγc.mono hD1)
      (fun t ht=>⟨g t,(hGood t ht).1,(hGood t ht).2⟩)).congr ?_
    intro t ht
    change g t=Q (γ t)
    rw [←(hGood t ht).2]
    exact (hPi.leftInvOn_invFunOn (hGood t ht).1).symm
  let Wf : ℝ→ℝ := fun t=>(ζ t-g t).re
  have Wc : ContinuousOn Wf D := continuous_re.continuousOn.comp
    ((hζc.mono hD1).sub hgC) (mapsTo_univ _ _)
  have hInt (t : ℝ) (ht : t∈D) : ∃ n : ℤ,ζ t=g t+n := by
    exact hFib _ (hBS (hGood t ht).1) _ (hζS (hD1 ht))
      ((hGood t ht).2.trans (hζP t (hD1 ht)).symm)
  have hWInt : ∀ t∈D,∃ n : ℤ,Wf t=n := by
    intro t ht
    obtain ⟨n,hn⟩ := hInt t ht
    refine ⟨n,?_⟩
    dsimp [Wf]
    rw [hn]
    simp
  let u := δ/2
  have hu : u∈D := ⟨half_pos hδ,half_lt_self hδ⟩
  obtain ⟨n,hn⟩ := hWInt u hu
  have hShift : ∀ t∈D,ζ t=g t+n := by
    intro t ht
    obtain ⟨m,hm⟩ := hInt t ht
    have he := GeneralMultibrot.PrimitiveAccessExhaustion.integer_continuous_constant
      isPreconnected_Ioo Wc hWInt ht hu
    rw [hn] at he
    have hm' : Wf t=(m:ℝ) := by dsimp [Wf];rw [hm];simp
    rw [hm'] at he
    have hmn : m=n := by exact_mod_cast he
    simpa [hmn] using hm
  refine ⟨x+n,(R.axisPhase_period x n).trans hx,tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩⟩
  · have h := (hg.mono_right nhdsWithin_le_nhds).add_const (n:ℂ)
    push_cast
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
    exact (hShift t ht).symm
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t ht
    exact hζS ht

end GeneralMultibrot.CanonicalFullContinuum
