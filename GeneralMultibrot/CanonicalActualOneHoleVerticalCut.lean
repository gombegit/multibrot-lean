/-
Private general-degree Multibrot. Actual landed physical ray inside
a bounded one-hole neighborhood: lift its whole positive interval,
keep the true chosen lower mark (integer full fibers), and stop at
the FIRST chosen upper strip height. Actual compact bands force that
height to be reached as physical ray approaches the outer frontier.
Thus each actual cusp ray yields a genuine simple vertical crosscut
of every smaller one-hole strip, not a schematic radial cut.
-/
module
public import GeneralMultibrot.CanonicalActualOneHoleAccessLift
public import GeneralMultibrot.CanonicalActualStripMarkBlock
public import GeneralMultibrot.CanonicalCoreCutoff
public import GeneralMultibrot.CanonicalAllMarkedWidthMonotonicity

@[expose] public section
open Set Filter Topology Metric Complex Function unitInterval
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalQuadCore (S)
open GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalCoreArea (compact_band)
set_option maxHeartbeats 1800000

/-- Every physical point in a low/middle strip band stays in one
compact subset of actual outer domain, by AF low filter and compact
fundamental middle band. Thus a true lift approaching the physical
outer frontier crosses every prescribed smaller height. -/
theorem actual_one_hole_outer_height {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U)
    {P : ℂ→ℂ} {h : ℝ} (A : AF (U\K) (𝓝ˢ K) P h)
    {r : ℝ} (hr : 0<r) (hrh : r<h) :
    ∃ C : Set ℂ,IsCompact C∧C⊆U∧∀ z∈S h,z.im≤r→P z∈C := by
  obtain ⟨Q₀,hQ₀,hKQ,hQU⟩ := exists_compact_between hK hU hKU
  obtain ⟨η,hη,hLow⟩ := A.low (interior Q₀) (isOpen_interior.mem_nhdsSet.mpr hKQ)
  let δ := min (η/2) (r/2)
  have hδ : 0<δ := lt_min (half_pos hη) (half_pos hr)
  have hδη : δ<η := (min_le_left _ _).trans_lt (half_lt_self hη)
  let Q₁ := P '' {z|δ≤z.im∧z.im≤r}
  have hQ₁ : IsCompact Q₁ := compact_band A hδ hrh
  have hQ₁Y : Q₁⊆U\K := by
    rintro w ⟨z,hz,rfl⟩
    exact A.maps ⟨hδ.trans_le hz.1,hz.2.trans_lt hrh⟩
  refine ⟨Q₀∪Q₁,hQ₀.union hQ₁,union_subset hQU (hQ₁Y.trans sdiff_subset),?_⟩
  intro z hz hzr
  by_cases hi : z.im<δ
  · exact Or.inl (interior_subset (hLow _ hz (hi.trans hδη)))
  · exact Or.inr ⟨z,⟨le_of_not_gt hi,hzr⟩,rfl⟩

/-- Actual continuous lift of an access on its entire open parameter
interval, via the true AF covering and a contractible parameter
interval. No boundary endpoint limits are asserted yet. -/
theorem actual_AF_open_access_lift {Y : Set ℂ} (hY : IsOpen Y)
    {P : ℂ→ℂ} {h : ℝ} {N : Filter ℂ} (A : AF Y N P h)
    {γ : ℝ→ℂ} (hc : ContinuousOn γ (Ioo 0 1)) (hm : MapsTo γ (Ioo 0 1) Y) :
    ∃ ζ : ℝ→ℂ,ContinuousOn ζ (Ioo 0 1)∧MapsTo ζ (Ioo 0 1) (S h)∧
      ∀ t∈Ioo 0 1,P (ζ t)=γ t := by
  let D : Set ℝ := Ioo 0 1
  let t₀ : D := ⟨1/2,by constructor <;> norm_num⟩
  haveI : ContractibleSpace D := (convex_Ioo _ _).contractibleSpace ⟨t₀,t₀.2⟩
  haveI : LocallyPathConnectedSpace D := isOpen_Ioo.locallyPathConnectedSpace
  let g : C(D,Y) := ⟨fun t=>⟨γ t,hm t.2⟩,
    (continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk _⟩
  obtain ⟨z,hz,hzP⟩ := A.surj (γ t₀) (hm t₀.2)
  let z₀ : S h := ⟨z,hz⟩
  obtain ⟨L,⟨hL₀,hL⟩,_⟩ := (A.actual_cover hY).existsUnique_continuousMap_lifts
    g t₀ z₀ (Subtype.ext hzP)
  classical
  let ζ : ℝ→ℂ := fun t=>if ht:t∈D then (L ⟨t,ht⟩:ℂ) else z
  have hval (t : ℝ) (ht : t∈D) : ζ t=L ⟨t,ht⟩ := dif_pos ht
  have hζ : ContinuousOn ζ D := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp L.continuous).congr fun t=>(hval t t.2).symm
  refine ⟨ζ,hζ,fun t ht=>by rw [hval t ht];exact (L _).2,?_⟩
  intro t ht
  rw [hval t ht]
  exact congrArg Subtype.val (congrFun hL ⟨t,ht⟩)

/-- Actual proper simple one-hole vertical cut: any genuinely simple
landed physical access from K to the outer frontier U, staying in
U\K on the open interval, gives at every smaller chosen height r a
real first-hit strip crosscut at its true lower circular mark q.
The original physical ray is followed throughout its positive time. -/
theorem actual_one_hole_vertical_cut {K U : Set ℂ} {φ θ P : ℂ→ℂ} {h : ℝ}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K⊆U)
    (E : ExteriorPair K φ θ) (A : AF (U\K) (𝓝ˢ K) P h)
    (R : ReflectedOrdinaryEnd θ P h)
    (hFib : ∀ z∈S h,∀ w∈S h,P z=P w→∃ n : ℤ,w=z+n)
    {γ : ℝ→ℂ} (hγc : Continuous γ) (hγ0 : γ 0∈K) (hγ1 : γ 1∈frontier U)
    (hγm : MapsTo γ (Ioo 0 1) (U\K)) (hγI : InjOn γ (Ioo 0 1))
    {q : ℂ} (hq : ‖q‖=1) (hPhase : Tendsto (θ∘γ) (𝓝[>] (0:ℝ)) (𝓝 q))
    {r : ℝ} (hr : 0<r) (hrh : r<h) {x : ℝ} (hx : R.axisPhase x=q) :
    ∃ α : ProperIdealPath r 0 r univ univ, (α.path 0).re=x ∧ Injective α.path ∧
      ∃ T∈Ioo (0:ℝ) 1,∀ t∈Ioo (0:I) 1,P (α.path t)=γ ((t:ℝ)*T) := by
  have hY : IsOpen (U\K) := hU.sdiff hK.isClosed
  obtain ⟨ζ,hζc,hζm,hζP⟩ := actual_AF_open_access_lift hY A hγc.continuousOn hγm
  obtain ⟨y,hy,hζL⟩ := actual_one_hole_access_lift_lower_limit E (show (U\K)⊆Kᶜ from fun _ ht=>ht.2)
    A R hFib hγc.continuousOn hζc hζm hζP hq hPhase
  obtain ⟨n,hn⟩ := R.axisPhase_fibers.mp (hy.trans hx.symm)
  let ξ : ℝ→ℂ := fun t=>ζ t+n
  have hξc : ContinuousOn ξ (Ioo 0 1) := hζc.add continuousOn_const
  have hξm : MapsTo ξ (Ioo 0 1) (S h) := fun t ht=>CanonicalIdeal.add_mem (hζm ht) n
  have hξP : ∀ t∈Ioo (0:ℝ) 1,P (ξ t)=γ t := by
    intro t ht
    change P (ζ t+n)=γ t
    rw [A.per (hζm ht) n,hζP t ht]
  have hξ0 : Tendsto ξ (𝓝[>] (0:ℝ)) (𝓝 (x:ℂ)) := by
    have hh := (hζL.mono_right nhdsWithin_le_nhds).add_const (n:ℂ)
    simpa [ξ,hn] using hh
  obtain ⟨C,hCc,hCU,hC⟩ := actual_one_hole_outer_height hK hU hKU A hr hrh
  have hγOut : γ 1∉C := fun he=>(show γ 1∉U from by
    simpa [hU.interior_eq] using (show γ 1∈closure U\interior U from hγ1).2) (hCU he)
  have hEv : ∀ᶠ t : ℝ in 𝓝[<] 1,γ t∉C :=
    (hγc.continuousAt (x:=(1:ℝ))).tendsto.mono_left nhdsWithin_le_nhds |>.eventually
      (hCc.isClosed.isOpen_compl.mem_nhds hγOut)
  have hEvI : ∀ᶠ t : ℝ in 𝓝[<] 1,t∈Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  obtain ⟨T,hT',hTO⟩ := (hEvI.and hEv).exists
  have hTh : r<(ξ T).im := by
    by_contra! he
    exact hTO (hξP T hT' ▸ hC _ (hξm hT') he)
  -- Complete the lift on [0,T] at the finite lower endpoint, then
  -- choose its first intersection with the actual height r.
  let g : ℝ→ℂ := fun t=>ξ t
  have gC : ContinuousOn g (Ioo 0 T) := hξc.mono (Ioo_subset_Ioo_right hT'.2.le)
  have hEnd : Tendsto g (𝓝[<] T) (𝓝 (ξ T)) :=
    ((hξc.continuousAt (isOpen_Ioo.mem_nhds hT')).tendsto).mono_left nhdsWithin_le_nhds
  let B := Path.ofContinuousOnIoo hT'.1 gC hξ0 hEnd
  have hB (t : I) (ht : t∈Ioo (0:I) 1) :
      B t=ξ ((t:ℝ)*T) := by
    rw [show B t=g (AffineMap.lineMap (0:ℝ) T (t:ℝ)) from Path.ofContinuousOnIoo_apply_of_mem_Ioo _ _ _ _ ht]
    simp [g,AffineMap.lineMap_apply_ring,mul_comm]
  let b : I→ℝ := fun t=>(B t).im
  have bc : Continuous b := continuous_im.comp B.continuous
  have hb0 : b 0=0 := by simp [b,B.source]
  have hb1 : b 1=(ξ T).im := by simp [b,B.target]
  let D : Set I := b⁻¹' {r}
  have hDn : D.Nonempty := by
    obtain ⟨t,_,ht⟩ := isPreconnected_univ.intermediate_value (mem_univ (0:I))
      (mem_univ (1:I)) bc.continuousOn (by rw [hb0,hb1];exact ⟨hr.le,hTh.le⟩)
    exact ⟨t,ht⟩
  have hDc : IsCompact D := (isClosed_singleton.preimage bc).isCompact
  obtain ⟨t₀,ht₀,hMin⟩ := hDc.exists_isMinOn hDn continuous_subtype_val.continuousOn
  have hEq : b t₀=r := ht₀
  have h0 : 0<t₀ := lt_of_le_of_ne t₀.2.1 (fun he=>by
    have hh := hEq
    rw [←he,hb0] at hh
    exact hr.ne' hh.symm)
  have h1 : t₀<1 := lt_of_le_of_ne t₀.2.2 (fun he=>by
    have hh := hEq
    rw [he,hb1] at hh
    exact hTh.ne hh.symm)
  have hBefore {t : I} (ht : t<t₀) : b t<r := by
    by_contra! hh
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc (show (0:I)≤t from t.2.1)
      bc.continuousOn (show r∈Icc (b 0) (b t) from by rw [hb0];exact ⟨hr.le,hh⟩)
    exact (not_lt_of_ge (hMin (show s∈D from he))) (hs.2.trans_lt ht)
  have hConv (t : I) : ((Icc.convexComb (0:I) t₀ t:I):ℝ)=(t:ℝ)*(t₀:ℝ) := by
    simp [Icc.coe_convexComb]
  let α₀ := B.subpath 0 t₀
  let α : ProperIdealPath r 0 r univ univ :=
    ⟨α₀.toContinuousMap,
      fun t ht=>by
        have hT0 : Icc.convexComb (0:I) t₀ t∈Ioo (0:I) 1 := by
          change 0<((Icc.convexComb (0:I) t₀ t:I):ℝ) ∧ ((Icc.convexComb (0:I) t₀ t:I):ℝ)<1
          rw [hConv]
          exact ⟨mul_pos ht.1 h0,(mul_le_of_le_one_left t₀.2.1 t.2.2).trans_lt h1⟩
        have he := hBefore (t:=Icc.convexComb 0 t₀ t) (by
          change ((Icc.convexComb (0:I) t₀ t:I):ℝ)<(t₀:ℝ)
          rw [hConv]
          exact mul_lt_of_lt_one_left h0 ht.2)
        change (B (Icc.convexComb 0 t₀ t)).im∈Ioo 0 r
        rw [hB _ hT0]
        exact ⟨(hξm ⟨mul_pos hT0.1 hT'.1,
          (mul_le_of_le_one_left hT'.1.le hT0.2.le).trans_lt hT'.2⟩).1,
          by change (ξ (((Icc.convexComb 0 t₀ t:I):ℝ)*T)).im<r;rw [←hB _ hT0];exact he⟩,
      by simp [α₀,B.source],by simp [α₀,b,show b t₀=r from ht₀]⟩
  refine ⟨α,by simp [α,α₀,B.source],?_,(t₀:ℝ)*T,⟨mul_pos h0 hT'.1,
    (mul_le_of_le_one_left hT'.1.le h1.le).trans_lt hT'.2⟩,?_⟩
  · intro s t he
    have hβ := B.source
    -- The physical positive-time projection is injective; at 0 its
    -- ideal height is zero and no interior point has zero height.
    have hI (u : I) (hu : 0<u) :
        Icc.convexComb (0:I) t₀ u∈Ioo (0:I) 1 := by
      change 0<((Icc.convexComb (0:I) t₀ u:I):ℝ)∧((Icc.convexComb (0:I) t₀ u:I):ℝ)<1
      rw [hConv]
      exact ⟨mul_pos hu h0,(mul_le_of_le_one_left t₀.2.1 u.2.2).trans_lt h1⟩
    by_cases hs : s=0
    · subst s
      by_contra ht
      have ht0 : 0<t := lt_of_le_of_ne t.2.1 ht
      have hh := (hξm ⟨mul_pos (hI t ht0).1 hT'.1,
        (mul_le_of_le_one_left hT'.1.le (hI t ht0).2.le).trans_lt hT'.2⟩).1
      have hh' : 0<(α.path t).im := by change 0<(B (Icc.convexComb 0 t₀ t)).im;rw [hB _ (hI t ht0)];exact hh
      rw [←he,α.start.2] at hh';exact (lt_irrefl _) hh'
    by_cases ht : t=0
    · subst t
      have hs0 : 0<s := lt_of_le_of_ne s.2.1 (Ne.symm hs)
      have hh := (hξm ⟨mul_pos (hI s hs0).1 hT'.1,
        (mul_le_of_le_one_left hT'.1.le (hI s hs0).2.le).trans_lt hT'.2⟩).1
      have hh' : 0<(α.path s).im := by change 0<(B (Icc.convexComb 0 t₀ s)).im;rw [hB _ (hI s hs0)];exact hh
      rw [he,α.start.2] at hh';exact False.elim ((lt_irrefl _) hh')
    have hs0 : 0<s := lt_of_le_of_ne s.2.1 (Ne.symm hs)
    have ht0 : 0<t := lt_of_le_of_ne t.2.1 (Ne.symm ht)
    have hu := hI s hs0
    have hv := hI t ht0
    change B (Icc.convexComb 0 t₀ s)=B (Icc.convexComb 0 t₀ t) at he
    rw [hB _ hu,hB _ hv] at he
    have hP := congrArg P he
    rw [hξP _ ⟨mul_pos hu.1 hT'.1,(mul_le_of_le_one_left hT'.1.le hu.2.le).trans_lt hT'.2⟩,
      hξP _ ⟨mul_pos hv.1 hT'.1,(mul_le_of_le_one_left hT'.1.le hv.2.le).trans_lt hT'.2⟩] at hP
    have he' := hγI ⟨mul_pos hu.1 hT'.1,(mul_le_of_le_one_left hT'.1.le hu.2.le).trans_lt hT'.2⟩
      ⟨mul_pos hv.1 hT'.1,(mul_le_of_le_one_left hT'.1.le hv.2.le).trans_lt hT'.2⟩ hP
    rw [hConv,hConv] at he'
    apply Subtype.ext
    exact mul_right_cancel₀ (show (t₀:ℝ)≠0 from (show 0<(t₀:ℝ) from h0).ne')
      (mul_right_cancel₀ hT'.1.ne' he')
  · intro t ht
    have hT0 : Icc.convexComb (0:I) t₀ t∈Ioo (0:I) 1 := by
      change 0<((Icc.convexComb (0:I) t₀ t:I):ℝ)∧((Icc.convexComb (0:I) t₀ t:I):ℝ)<1
      rw [hConv]
      exact ⟨mul_pos ht.1 h0,(mul_le_of_le_one_left t₀.2.1 t.2.2).trans_lt h1⟩
    change P (B (Icc.convexComb 0 t₀ t))=_
    rw [hB _ hT0,hξP _ ⟨mul_pos hT0.1 hT'.1,(mul_le_of_le_one_left hT'.1.le hT0.2.le).trans_lt hT'.2⟩]
    congr 1
    rw [hConv]
    ring

end GeneralMultibrot.CanonicalFullContinuum
