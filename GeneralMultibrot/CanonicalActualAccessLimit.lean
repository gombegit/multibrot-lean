/-
Private general-degree Multibrot.
Actual ordinary prime-end direction of a connected approach to a physical
boundary point of a full continuum. The proof uses short total images of
physical circles and radial shadows; it does not assume locally connected
Julia boundary, nor pointwise boundary extension of the inverse chart.
-/
module
public import GeneralMultibrot.CanonicalAccessShadow
public import GeneralMultibrot.TauCeti.Topology.ClusterSet

@[expose] public section
open Set Filter Topology MeasureTheory Metric Complex Function Bornology
open scoped Real ENNReal
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)

lemma shadow_mul_pos (L : ℂ→L[ℝ] ℝ) {z : ℂ} {s : ℝ} (hs : 0<s) :
    shadow L ((s:ℂ)*z)=shadow L z := by
  rw [shadow,shadow,norm_mul,norm_real,Real.norm_of_nonneg hs.le]
  change L (s • z)/(s*‖z‖)=L z/‖z‖
  rw [map_smul,smul_eq_mul,mul_div_mul_left _ _ hs.ne']

lemma shadow_continuousOn (L : ℂ→L[ℝ] ℝ) :
    ContinuousOn (shadow L) exterior :=
  L.continuous.continuousOn.div continuous_norm.continuousOn fun w hw=>ne_of_gt (one_pos.trans hw)

lemma shadow_abs_le_one (L : ℂ→L[ℝ] ℝ) (hL : ‖L‖≤1) {w : ℂ} (hw : w∈exterior) :
    |shadow L w|≤1 := by
  rw [shadow,abs_div,abs_of_nonneg (norm_nonneg _)]
  exact (div_le_one (one_pos.trans hw)).mpr ((L.le_opNorm w).trans (by nlinarith [norm_nonneg w]))

/-- Every angular direction of a physical point inside a small ball
is also attained at a genuine exterior point of its boundary sphere.
We follow the genuine ordinary radial path outward to infinity. -/
theorem radial_shadow_hits_circle {K : Set ℂ} {φ θ : ℂ→ℂ} (E : ExteriorPair K φ θ)
    {p z : ℂ} {r : ℝ} (hr : 0<r) (hz : z∈Kᶜ∩ball p r)
    (L : ℂ→L[ℝ] ℝ) :
    shadow L (θ z)∈(shadow L ∘ θ) '' (Kᶜ∩sphere p r) := by
  have hw : 1<‖θ z‖ := E.theta_maps hz.1
  have h1 : ∀ᶠ u in cobounded ℂ,r+‖p‖<‖φ u‖ :=
    (tendsto_norm_cobounded_atTop.comp E.phi_far).eventually (eventually_gt_atTop _)
  obtain ⟨M,_,hM⟩ := (hasBasis_cobounded_norm (E:=ℂ)).eventually_iff.mp h1
  let T := max 2 (M+1)
  have hT : 1<T := one_lt_two.trans_le (le_max_left _ _)
  have hTe : M≤‖(T:ℂ)*θ z‖ := by
    rw [norm_mul,norm_real,Real.norm_of_nonneg (by linarith : 0≤T)]
    have hMT : M<T := lt_of_lt_of_le (by linarith : M<M+1) (le_max_right _ _)
    exact hMT.le.trans (le_mul_of_one_le_right (by linarith) hw.le)
  have hfar := hM hTe
  let g : ℝ→ℂ := fun t=>φ ((t:ℂ)*θ z)
  have hge : ∀ t∈Icc 1 T, (t:ℂ)*θ z∈exterior := by
    intro t ht
    change 1<‖(t:ℂ)*θ z‖
    rw [norm_mul,norm_real,Real.norm_of_nonneg (zero_le_one.trans ht.1)]
    exact hw.trans_le (le_mul_of_one_le_left (norm_nonneg _) ht.1)
  have hgc : ContinuousOn g (Icc 1 T) :=
    E.phi_diff.continuousOn.comp (by fun_prop) hge
  have hg1 : g 1=z := by dsimp [g]; rw [one_mul,E.right _ hz.1]
  have hgT : r<dist (g T) p := by
    rw [dist_eq_norm]
    have h := norm_sub_norm_le (g T) p
    linarith
  have hgcont : ContinuousOn (fun t=>dist (g t) p) (Icc 1 T) := continuous_dist.continuousOn.comp (hgc.prodMk continuousOn_const) (mapsTo_univ _ _)
  obtain ⟨t,ht,hte⟩ := intermediate_value_Icc hT.le hgcont
    ⟨by rw [hg1]; exact (mem_ball.mp hz.2).le,hgT.le⟩
  have hφ : g t∈Kᶜ := E.phi_maps (hge t ht)
  refine ⟨g t,⟨hφ,mem_sphere.mpr hte⟩,?_⟩
  change shadow L (θ (φ ((t:ℂ)*θ z)))=shadow L (θ z)
  rw [E.left _ (hge t ht),shadow_mul_pos L (one_pos.trans_le ht.1)]

theorem connected_shadow_oscillation {K S : Set ℂ} {φ θ : ℂ→ℂ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K)
    {p : ℂ} {r R : ℝ} (hr : 0<r) (hrR : r<R)
    (hS : IsPreconnected S) (hSK : S⊆Kᶜ∩ball p r)
    (L : ℂ→L[ℝ] ℝ) (hL : ‖L‖≤1) {x y : ℂ} (hx : x∈S) (hy : y∈S) :
    ENNReal.ofReal |shadow L (θ x)-shadow L (θ y)|≤
      2*TauCeti.circleImageLength θ (Kᶜ∩ball p R) p r := by
  let O := Kᶜ∩ball p R
  have hO : IsOpen O := hK.isClosed.isOpen_compl.inter isOpen_ball
  have hSc : ContinuousOn (shadow L ∘ θ) S :=
    (shadow_continuousOn L).comp (E.theta_diff.continuousOn.mono (hSK.trans inter_subset_left))
      (fun a ha=>E.theta_maps (hSK ha).1)
  have hPre : IsPreconnected ((shadow L ∘ θ) '' S) := hS.image _ hSc
  have hsub : (shadow L ∘ θ) '' S ⊆ (shadow L ∘ θ) '' (O∩sphere p r) := by
    rintro v ⟨z,hz,rfl⟩
    obtain ⟨w,hw,he⟩ := radial_shadow_hits_circle E hr (hSK hz) L
    exact ⟨w,⟨⟨hw.1,mem_ball.mpr ((mem_sphere.mp hw.2) ▸ hrR)⟩,hw.2⟩,he⟩
  have hx' : shadow L (θ x)∈(shadow L ∘ θ) '' S := ⟨x,hx,rfl⟩
  have hy' : shadow L (θ y)∈(shadow L ∘ θ) '' S := ⟨y,hy,rfl⟩
  have hm : uIcc (shadow L (θ x)) (shadow L (θ y))⊆(shadow L ∘ θ) '' S :=
    hPre.ordConnected.uIcc_subset hx' hy'
  have hh := (measure_mono (hm.trans hsub)).trans
    (circle_shadow_measure hO (E.theta_diff.mono inter_subset_left)
      (fun w hw=>E.theta_maps hw.1) L hL p hr)
  rw [uIcc,Real.volume_Icc,max_sub_min_eq_abs] at hh
  simpa [O,abs_sub_comm] using hh

/-- Short-circle energy forces a connected physical approach to have a
unique genuine ideal-circle coordinate in the ordinary exterior pair.
This works for an actual landing ray's connected tail, or an actual
Jordan sector incident to the boundary, without global LC. -/
theorem unique_direction_of_connected_approach {K B : Set ℂ} {φ θ : ℂ→ℂ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K) {p : ℂ} (hp : p∈K)
    (hB : B⊆Kᶜ) (hpB : p∈closure B)
    (hApproach : TauCeti.IsPreconnectedApproachAt B p) :
    ∃ q : ℂ,‖q‖=1 ∧ Tendsto θ (𝓝[B] p) (𝓝 q) := by
  let O := Kᶜ∩ball p 1
  have hO : IsOpen O := hK.isClosed.isOpen_compl.inter isOpen_ball
  obtain ⟨M,hM⟩ := E.theta_bdd (‖p‖+1)
  have hOb : IsBounded (θ '' O) := isBounded_closedBall.subset fun w hw=>by
    obtain ⟨z,hz,rfl⟩ := hw
    have hzR : ‖z‖<‖p‖+1 := by
      have h := norm_sub_norm_le z p
      have hz' := mem_ball.mp hz.2
      rw [dist_eq_norm] at hz'
      linarith
    exact mem_closedBall_zero_iff.mpr (hM z hz.1 hzR)
  have hθinj : InjOn θ Kᶜ := fun x hx y hy he=>by
    rw [←E.right _ hx,he,E.right _ hy]
  have hDir : ∫⁻ z in O,‖deriv θ z‖ₑ^2≠⊤ :=
    TauCeti.lintegral_enorm_deriv_sq_ne_top_of_isBounded
      (fun z hz=>E.theta_diff.differentiableAt (hK.isClosed.isOpen_compl.mem_nhds hz.1))
      hO.measurableSet.nullMeasurableSet (hθinj.mono inter_subset_left) hOb
  have hCauchy : ∀ ε>0,∃ δ>0,∀ x∈B∩ball p δ,∀ y∈B∩ball p δ,dist (θ x) (θ y)≤ε := by
    intro ε hε
    let a := ε/16
    have ha : 0<a := by dsimp [a]; positivity
    obtain ⟨r,hr,hshort⟩ := TauCeti.exists_circleImageLength_lt_of_lintegral_ne_top θ p hDir
      (c:=ENNReal.ofReal a) (by simpa using ha) one_pos
    obtain ⟨V,hV,hVr,hpre⟩ := (TauCeti.isPreconnectedApproachAt_def.mp hApproach)
      (ball p r) (ball_mem_nhds _ hr.1)
    have hsub : B∩V⊆Kᶜ∩ball p r := fun z hz=>⟨hB hz.1,hVr hz.2⟩
    have hnear := E.near hp (show 1<1+a by linarith)
    obtain ⟨δ,hδ,hδV⟩ := Metric.mem_nhds_iff.mp (inter_mem hV hnear)
    refine ⟨δ,hδ,?_⟩
    intro x hx y hy
    have hx' : x∈B∩V := ⟨hx.1,(hδV hx.2).1⟩
    have hy' : y∈B∩V := ⟨hy.1,(hδV hy.2).1⟩
    have hxn : ‖θ x‖<1+a := (hδV hx.2).2 (hB hx.1)
    have hyn : ‖θ y‖<1+a := (hδV hy.2).2 (hB hy.1)
    have hxx : 1<‖θ x‖ := E.theta_maps (hB hx.1)
    have hyy : 1<‖θ y‖ := E.theta_maps (hB hy.1)
    have hcoord : ∀ L : ℂ→L[ℝ] ℝ, ‖L‖≤1→|L (θ x)-L (θ y)|≤4*a := by
      intro L hL
      have h := connected_shadow_oscillation E hK hr.1 hr.2 hpre hsub L hL hx' hy'
      have h' : ENNReal.ofReal |shadow L (θ x)-shadow L (θ y)|≤ENNReal.ofReal (2*a) := by
        calc _ ≤ 2*TauCeti.circleImageLength θ O p r := h
          _ ≤ 2*ENNReal.ofReal a := mul_le_mul' le_rfl hshort.le
          _ = ENNReal.ofReal (2*a) := by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
      have hs := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0≤2*a)).mp h'
      have hxS := shadow_abs_le_one L hL hxx
      have hyS := shadow_abs_le_one L hL hyy
      have hxe : L (θ x)=shadow L (θ x)*‖θ x‖ := by
        rw [shadow,div_mul_cancel₀ _ (ne_of_gt (one_pos.trans hxx))]
      have hye : L (θ y)=shadow L (θ y)*‖θ y‖ := by
        rw [shadow,div_mul_cancel₀ _ (ne_of_gt (one_pos.trans hyy))]
      calc |L (θ x)-L (θ y)| =
          |(shadow L (θ x)-shadow L (θ y))+
            (shadow L (θ x)*(‖θ x‖-1)-shadow L (θ y)*(‖θ y‖-1))| := by rw [hxe,hye]; ring_nf
        _ ≤ |shadow L (θ x)-shadow L (θ y)|+
            (|shadow L (θ x)*(‖θ x‖-1)|+|shadow L (θ y)*(‖θ y‖-1)|) :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
        _ ≤ 4*a := by
          rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hxx.le),abs_of_nonneg (sub_nonneg.mpr hyy.le)]
          have hx' := mul_le_mul_of_nonneg_right hxS (sub_nonneg.mpr hxx.le)
          have hy' := mul_le_mul_of_nonneg_right hyS (sub_nonneg.mpr hyy.le)
          linarith
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    rw [sub_re,sub_im]
    have hRe := hcoord Complex.reCLM (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z=>by simpa using abs_re_le_norm z))
    have hIm := hcoord Complex.imCLM (ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z=>by simpa using abs_im_le_norm z))
    dsimp [a] at hRe hIm
    linarith
  obtain ⟨q,hq⟩ := TauCeti.exists_tendsto_of_forall_exists hCauchy
  haveI : (𝓝[B] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hpB
  have hpos : 1≤‖q‖ := ge_of_tendsto hq.norm ((show ∀ᶠ z in 𝓝[B] p,z∈B from self_mem_nhdsWithin).mono fun z hz=>
    (show 1<‖θ z‖ from E.theta_maps (hB hz)).le)
  have hn : ‖q‖≤1 := by
    by_contra! e
    let R := (1+‖q‖)/2
    have hR : 1<R := by dsimp [R]; linarith
    have hv := (hq.norm.eventually (lt_mem_nhds (show R<‖q‖ by dsimp [R]; linarith)))
    have hnear : ∀ᶠ z in 𝓝[B] p, ‖θ z‖<R := by
      filter_upwards [E.near hp hR |>.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz hzB
      exact hz (hB hzB)
    exact (hnear.and hv).exists.elim fun z hz=>not_lt_of_ge hz.2.le hz.1
  exact ⟨q,le_antisymm hn hpos,hq⟩

end GeneralMultibrot.CanonicalFullContinuum
