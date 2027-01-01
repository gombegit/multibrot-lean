/-
Private general-degree Multibrot. Actual ordinary inverse marking has
a genuine analytic extension at its finite ideal HP endpoint, with
strictly positive real derivative. An actual HP geodesic approaches
that endpoint almost vertically; therefore an accessible radial
marker has the same physical landing along the true geodesic.
-/
module
public import GeneralMultibrot.CanonicalAccessibleApproach
public import GeneralMultibrot.CanonicalOrdinarySideClass

@[expose] public section
open Set Filter Topology Function Complex Bornology
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalIdeal
open CanonicalQuadCore (S)

lemma hp_real_neBot (x : ℝ) : (𝓝[upperHP] (x:ℂ)).NeBot := by
  have hf : Tendsto (fun t : ℝ=>(x:ℂ)+t*I) (𝓝[>] (0:ℝ)) (𝓝[upperHP] (x:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h0 := ((by fun_prop : Continuous (fun t : ℝ=>(x:ℂ)+t*I)).tendsto (0:ℝ))
      simpa using h0.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 (0:ℝ) from nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [upperHP] using ht
  exact hf.neBot

/-- The inverse ordinary coordinate comes from a real-determinant-one
Möbius map followed by a logarithm of positive real value at the
ordinary endpoint. It extends analytically with positive real
derivative there; there is no assertion at nonordinary ideal points. -/
theorem actual_ordinary_inverse_analytic {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h)
    {base : ι} {x : ℝ} (m : HPOrdinaryPoint H base x) :
    ∃ G : ℂ→ℂ,∃ k : ℝ,0<k∧G (x:ℂ)=(m.mark:ℂ)∧HasDerivAt G (k:ℂ) (x:ℂ)∧
      EqOn G (m.T'∘sl (h base)) upperHP := by
  obtain ⟨a,b,c,d,M⟩ := exists_mob (H.pos base) (H.pos m.e) m.L.symm
  let r := Real.exp (π*m.mark/h m.e)
  have hr : 0<r := Real.exp_pos _
  have hse : se (h m.e) (m.mark:ℂ)=(r:ℂ) := by unfold se r;push_cast;rfl
  let F := 𝓝[upperHP] (x:ℂ)
  let Q := fun z : ℂ=>se (h m.e) (m.T' (sl (h base) z))
  have hQ : Tendsto Q F (𝓝 (r:ℂ)) := by
    have he := (se_diff (h m.e)).continuous.continuousAt.tendsto.comp
      (m.inverse_limit.mono_right nhdsWithin_le_nhds)
    change Tendsto Q F (𝓝 (se (h m.e) (m.mark:ℂ))) at he
    rw [hse] at he
    exact he
  have hEq : ∀ z∈upperHP,Q z*((c:ℂ)*z+d)=(a:ℂ)*z+b := by
    intro z hz
    have he := M.eq _ (sl_maps (H.pos base) hz)
    change Q z*((c:ℂ)*se (h base) (sl (h base) z)+d)=(a:ℂ)*se (h base) (sl (h base) z)+b at he
    rw [se_sl (H.pos base) hz] at he
    exact he
  have hid : Tendsto (fun z : ℂ=>z) F (𝓝 (x:ℂ)) := continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hL := hQ.mul ((hid.const_mul (c:ℂ)).add_const (d:ℂ))
  have hR := (hid.const_mul (a:ℂ)).add_const (b:ℂ)
  letI : F.NeBot := hp_real_neBot x
  have hEq' : (fun z=>Q z*((c:ℂ)*z+d))=ᶠ[F](fun z=>(a:ℂ)*z+b) :=
    eventually_mem_nhdsWithin.mono (fun z hz=>hEq z hz)
  have hLim := tendsto_nhds_unique (hL.congr' hEq') hR
  have hn : c*x+d≠0 := by
    intro he
    have hnC : (c:ℂ)*x+d=0 := by exact_mod_cast he
    rw [hnC,mul_zero] at hLim
    have heA : a*x+b=0 := by exact_mod_cast hLim.symm
    have hdet := M.det
    have e : (1:ℝ)=0 := calc
      1=a*d-b*c := hdet.symm
      _=a*(c*x+d)-c*(a*x+b) := by ring
      _=0 := by rw [he,heA];ring
    exact one_ne_zero e
  let M₀ := realMobius a b c d
  have hMX : M₀ (x:ℂ)=(r:ℂ) := (div_eq_iff (by exact_mod_cast hn)).mpr hLim.symm
  have hnC : (c:ℂ)*x+d≠0 := by exact_mod_cast hn
  have hMder0 := (((hasDerivAt_id (x:ℂ)).const_mul (a:ℂ)).add_const (b:ℂ)).div
    (((hasDerivAt_id (x:ℂ)).const_mul (c:ℂ)).add_const (d:ℂ)) (by simpa using hnC)
  let q := (a*d-b*c)/(c*x+d)^2
  have hMder : HasDerivAt M₀ (q:ℂ) (x:ℂ) := by
    convert hMder0 using 1
    · rfl
    · dsimp [q]
      push_cast
      ring
  have hq : 0<q := by dsimp [q];rw [M.det];exact div_pos one_pos (sq_pos_of_ne_zero hn)
  let G := sl (h m.e)∘M₀
  have hGx : G (x:ℂ)=(m.mark:ℂ) := by
    change sl (h m.e) (M₀ (x:ℂ))=_
    rw [hMX,sl,←ofReal_log hr.le]
    dsimp [r]
    rw [Real.log_exp]
    push_cast
    field_simp [show (h m.e:ℂ)≠0 by exact_mod_cast (H.pos m.e).ne',ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hLog : HasDerivAt (sl (h m.e)) (((h m.e/π:ℝ):ℂ)*(r:ℂ)⁻¹) (r:ℂ) :=
    (Complex.hasDerivAt_log (Or.inl (by simpa using hr))).const_mul _
  have hGd := (hMX.symm ▸ hLog :
    HasDerivAt (sl (h m.e)) (((h m.e/π:ℝ):ℂ)*(r:ℂ)⁻¹) (M₀ (x:ℂ))).comp (x:ℂ) hMder
  let k := (h m.e/π)*r⁻¹*q
  have hk : 0<k := mul_pos (mul_pos (div_pos (H.pos _) Real.pi_pos) (inv_pos.mpr hr)) hq
  refine ⟨G,k,hk,hGx,?_,?_⟩
  · exact_mod_cast hGd
  · intro z hz
    have hcd : c≠0∨d≠0 := by by_contra! he;obtain ⟨hc,hd⟩ := he;simp [hc,hd] at hn
    have hM : M₀ z=Q z := (div_eq_iff (realMobius_den hcd hz)).mpr (hEq z hz).symm
    dsimp [G,Function.comp_def]
    rw [hM]
    exact sl_se (H.pos m.e) (m.L.m' (sl_maps (H.pos base) hz))

/-- Genuine semicircle has vanishing lateral displacement divided by
its height at either real endpoint. -/
theorem actual_geodesic_almost_vertical {x y : ℝ} (hxy : x≠y) :
    Tendsto (fun z : ℂ=>(z.re-x)/z.im) (𝓝[hpGeodesic x y] (x:ℂ)) (𝓝 0) := by
  let F := 𝓝[hpGeodesic x y] (x:ℂ)
  have hIm : Tendsto Complex.im F (𝓝 0) := by simpa using continuous_im.continuousAt.tendsto.mono_left (show F≤𝓝 (x:ℂ) from nhdsWithin_le_nhds)
  have hRe : Tendsto Complex.re F (𝓝 x) := by simpa using continuous_re.continuousAt.tendsto.mono_left (show F≤𝓝 (x:ℂ) from nhdsWithin_le_nhds)
  have hD : Tendsto (fun z : ℂ=>y-z.re) F (𝓝 (y-x)) := hRe.const_sub y
  have h := hIm.div hD (sub_ne_zero.mpr hxy.symm)
  rw [zero_div] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hn : y-z.re≠0 := by
    intro e
    have e' : z.re=y := by linarith
    have hEq := hz.2
    rw [e',sub_self,mul_zero] at hEq
    linarith [sq_pos_of_pos hz.1]
  apply (div_eq_div_iff hn hz.1.ne').mpr
  nlinarith [hz.2]

/-- A genuine accessible ordinary marker gives a physical landing
of the actual marked HP geodesic at that endpoint, in all approaches
along the geodesic itself. -/
theorem actual_accessible_geodesic_landing {ι : Type*} {Y : Set ℂ}
    {N : ι→Filter ℂ} {P : ι→ℂ→ℂ} {h : ι→ℝ} (H : Sys Y N P h)
    (hY : IsBounded Y) {base : ι} {x y : ℝ} (hxy : x≠y)
    (m : HPOrdinaryPoint H base x) {l : ℂ}
    (hRad : Tendsto (fun t : ℝ=>P m.e ((m.mark:ℂ)+t*I)) (𝓝[>] 0) (𝓝 l)) :
    Tendsto (physicalHP (P base) (h base)) (𝓝[hpGeodesic x y] (x:ℂ)) (𝓝 l) := by
  obtain ⟨G,k,hk,hGx,hGd,hGE⟩ := actual_ordinary_inverse_analytic H m
  let F := 𝓝[hpGeodesic x y] (x:ℂ)
  have h0 : F≤𝓝[≠] (x:ℂ) := nhdsWithin_mono _ (fun z hz he=>by
    have e := congrArg Complex.im he
    simp at e
    exact hz.1.ne' e)
  have hS : Tendsto (fun z : ℂ=>(G z-(m.mark:ℂ))/(z-(x:ℂ))) F (𝓝 (k:ℂ)) := by
    have hSlope := hGd.tendsto_slope.mono_left h0
    change Tendsto (slope G (x:ℂ)) F (𝓝 (k:ℂ)) at hSlope
    have he : slope G (x:ℂ)=(fun z : ℂ=>(G z-(m.mark:ℂ))/(z-(x:ℂ))) := by
      funext z
      rw [slope_def_field,hGx]
    rwa [he] at hSlope
  -- Geodesic chord divided by its height tends to I.
  have hRe := (actual_geodesic_almost_vertical hxy).ofReal
  have hChord : Tendsto (fun z : ℂ=>(z-(x:ℂ))/(z.im:ℂ)) F (𝓝 I) := by
    have h := hRe.add_const I
    refine (by simpa using h : Tendsto _ F (𝓝 I)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hn : (z.im:ℂ)≠0 := by exact_mod_cast hz.1.ne'
    have he : z-(x:ℂ)=((z.re-x:ℝ):ℂ)+(z.im:ℂ)*I := by apply Complex.ext <;> simp
    rw [he]
    push_cast
    field_simp
  have hGscale : Tendsto (fun z : ℂ=>(G z-(m.mark:ℂ))/(z.im:ℂ)) F (𝓝 ((k:ℂ)*I)) := by
    have hh := hS.mul hChord
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hn : z-(x:ℂ)≠0 := sub_ne_zero.mpr (fun e=>by
      have e' := congrArg Complex.im e;simp at e';exact hz.1.ne' e')
    field_simp
  have hReScale : Tendsto (fun z : ℂ=>((G z).re-m.mark)/z.im) F (𝓝 0) := by
    have he := continuous_re.continuousAt.tendsto.comp hGscale
    change Tendsto (fun z : ℂ=>((G z-(m.mark:ℂ))/(z.im:ℂ)).re) F (𝓝 (((k:ℂ)*I).re)) at he
    simpa [div_ofReal_re,sub_re,mul_re] using he
  have hImScale : Tendsto (fun z : ℂ=>(G z).im/z.im) F (𝓝 k) := by
    have he := continuous_im.continuousAt.tendsto.comp hGscale
    change Tendsto (fun z : ℂ=>((G z-(m.mark:ℂ))/(z.im:ℂ)).im) F (𝓝 (((k:ℂ)*I).im)) at he
    simpa [div_ofReal_im,sub_im,mul_im] using he
  let T := m.T'∘sl (h base)
  have hRatio : Tendsto (fun z : ℂ=>((T z).re-m.mark)/(T z).im) F (𝓝 0) := by
    have hRatio0 := hReScale.div hImScale hk.ne'
    rw [zero_div] at hRatio0
    refine hRatio0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    have e : G z=T z := hGE hz.1
    change (((G z).re-m.mark)/z.im)/((G z).im/z.im)=((T z).re-m.mark)/(T z).im
    rw [e]
    have ht : (T z)∈S (h m.e) := m.L.m' (sl_maps (H.pos base) hz.1)
    field_simp [hz.1.ne',ht.1.ne']
  have hIm : Tendsto (fun z : ℂ=>(T z).im) F (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hmono : F≤𝓝[upperHP] (x:ℂ) := nhdsWithin_mono _ (show hpGeodesic x y⊆upperHP from fun _ hz=>hz.1)
      have hh := (m.inverse_limit.mono_left hmono).mono_right nhdsWithin_le_nhds
      have hComp := continuous_im.continuousAt.tendsto.comp hh
      have he : (Complex.im∘m.T'∘sl (h base))=(fun z=> (T z).im) := by funext z;rfl
      rw [he] at hComp
      simpa using hComp
    · exact (show ∀ᶠ z in F,z∈hpGeodesic x y from self_mem_nhdsWithin).mono
        (fun z hz=>(m.L.m' (sl_maps (H.pos base) hz.1)).1)
  have he := actual_radial_almost_vertical_limit (H.af m.e) hY hRad hIm hRatio
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact m.L.symm.c _ (sl_maps (H.pos base) hz.1)

end GeneralMultibrot.CanonicalIdeal
