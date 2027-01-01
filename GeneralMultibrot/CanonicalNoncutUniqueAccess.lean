/-
Private general-degree Multibrot. Accessible noncut point of a full
continuum has at most one genuine radial ordinary access direction
in its intrinsic exterior chart. Two landed radial arms would form
a proper embedded line; Schoenflies straightens it, and the side
empty of the punctured continuum has a preconnected approach at
the landing. The true inverse exterior chart then has one limit
from that side, forcing the two directions to coincide.
-/
module
public import GeneralMultibrot.CanonicalLandedArcMark
public import GeneralMultibrot.ActualDynamicalSectorSeparation
public import GeneralMultibrot.RouteSfH
public import GeneralMultibrot.CanonicalAccessibleGeodesicLanding
public import GeneralMultibrot.TauCeti.Analysis.Convex.ClusterSet

@[expose] public section
open Set Filter Topology Metric Function Complex Bornology
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.ActualDynamicalSectorSeparation (extendLanding continuous_extendLanding)
open GeneralMultibrot.CanonicalIdeal (upperHP hp_real_neBot)
open GeneralMultibrot.RouteSf

/-- If two ordinary landed radial arms meet a noncut point, they have
the same direction. No LC is assumed at any point of K. -/
theorem actual_noncut_radial_access_unique {K : Set ℂ} {φ θ : ℂ→ℂ}
    (E : ExteriorPair K φ θ) (hK : IsCompact K) {p : ℂ} (hp : p∈K)
    (hNC : IsPreconnected (K\{p})) {u v : ℂ} (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hU : Tendsto (fun t : ℝ=>φ (((1+t:ℝ):ℂ)*u)) (𝓝[>] (0:ℝ)) (𝓝 p))
    (hV : Tendsto (fun t : ℝ=>φ (((1+t:ℝ):ℂ)*v)) (𝓝[>] (0:ℝ)) (𝓝 p)) :
    u=v := by
  by_contra huv
  let rU : ℝ→ℂ := fun t=>φ (((1+t:ℝ):ℂ)*u)
  let rV : ℝ→ℂ := fun t=>φ (((1+t:ℝ):ℂ)*v)
  let U := extendLanding rU p
  let V := extendLanding rV p
  have hrad {q : ℂ} (hq : ‖q‖=1) {t : ℝ} (ht : 0<t) :
      ((1+t:ℝ):ℂ)*q∈exterior := by
    change 1<‖((1+t:ℝ):ℂ)*q‖
    rw [norm_mul,hq,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
    linarith
  have hUc : Continuous U := continuous_extendLanding (E.phi_diff.continuousOn.comp (by fun_prop)
    (fun t ht=>hrad hu ht)) hU
  have hVc : Continuous V := continuous_extendLanding (E.phi_diff.continuousOn.comp (by fun_prop)
    (fun t ht=>hrad hv ht)) hV
  let L : ℝ→ℂ := fun t=>if t≤0 then U (-t) else V t
  have hL0 : L 0=p := by simp [L,U,extendLanding]
  have hLc : Continuous L := by
    refine ((hUc.comp continuous_neg).piecewise (s:=Iic (0:ℝ)) ?_ hVc)
    intro t ht
    have e : t=0 := by simpa using ht
    subst t
    simp [U,V,extendLanding]
  have hLneg {t : ℝ} (ht : t<0) : L t=φ (((1-t:ℝ):ℂ)*u) := by
    rw [show L t=U (-t) by simp [L,ht.le],show 1-t=1+(-t) by ring]
    simp [U,extendLanding,rU,neg_pos.mpr ht]
  have hLpos {t : ℝ} (ht : 0<t) : L t=φ (((1+t:ℝ):ℂ)*v) := by simp [L,V,rV,extendLanding,ht,not_le_of_gt ht]
  have hLK {t : ℝ} (ht : t≠0) : L t∈Kᶜ := by
    rcases lt_or_gt_of_ne ht with h|h
    · rw [hLneg h,show 1-t=1+(-t) by ring];exact E.phi_maps (hrad hu (neg_pos.mpr h))
    · rw [hLpos h];exact E.phi_maps (hrad hv h)
  have hθneg {t : ℝ} (ht : t<0) : θ (L t)=((1-t:ℝ):ℂ)*u := by
    rw [hLneg ht]
    exact E.left _ (by rw [show 1-t=1+(-t) by ring];exact hrad hu (neg_pos.mpr ht))
  have hθpos {t : ℝ} (ht : 0<t) : θ (L t)=((1+t:ℝ):ℂ)*v := by
    rw [hLpos ht];exact E.left _ (hrad hv ht)
  have hNorm {t : ℝ} (ht : t≠0) : ‖θ (L t)‖=1+|t| := by
    rcases lt_or_gt_of_ne ht with h|h
    · rw [hθneg h,norm_mul,hu,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith),abs_of_neg h]
      ring
    · rw [hθpos h,norm_mul,hv,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith),abs_of_pos h]
  have hLi : Injective L := by
    intro s t he
    by_cases hs : s=0
    · subst s
      by_contra ht
      exact hLK (Ne.symm ht) (by rw [←he,hL0];exact hp)
    by_cases ht : t=0
    · subst t
      exact False.elim (hLK hs (by rw [he,hL0];exact hp))
    have hNormEq := congrArg (fun z=>‖θ z‖) he
    rw [hNorm hs,hNorm ht] at hNormEq
    have hAbs : |s|=|t| := by linarith
    rcases abs_eq_abs.mp hAbs with hEq|hEq
    · exact hEq
    · have ht' : t=-s := by linarith
      subst t
      rcases lt_or_gt_of_ne hs with hs'|hs'
      · have hEq' := congrArg θ he
        rw [hθneg hs',hθpos (neg_pos.mpr hs')] at hEq'
        have hc : ((1-s:ℝ):ℂ)≠0 := by exact_mod_cast (show (1-s:ℝ)≠0 by linarith)
        have e : u=v := mul_left_cancel₀ hc (by simpa [sub_eq_add_neg] using hEq')
        exact False.elim (huv e)
      · have hEq' := congrArg θ he
        rw [hθpos hs',hθneg (neg_neg_of_pos hs')] at hEq'
        have hc : ((1+s:ℝ):ℂ)≠0 := by exact_mod_cast (show (1+s:ℝ)≠0 by linarith)
        have e : v=u := mul_left_cancel₀ hc (by simpa using hEq')
        exact False.elim (huv e.symm)
  have hProper : IsProperMap L := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hLc,?_⟩
    intro T hT
    obtain ⟨R,hR⟩ := hT.isBounded.exists_norm_le
    obtain ⟨M,hM⟩ := E.theta_bdd (R+1)
    apply (isCompact_iff_isClosed_bounded).mpr
    refine ⟨hT.isClosed.preimage hLc,isBounded_iff_forall_norm_le.mpr ⟨max M 0,?_⟩⟩
    intro s hs
    by_cases he : s=0
    · simp [he,le_max_right]
    have hh := hM (L s) (hLK he) (by linarith [hR _ hs])
    rw [hNorm he] at hh
    rw [Real.norm_eq_abs]
    linarith [le_max_left M 0]
  have hEmb : IsClosedEmbedding L :=
    IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr ⟨hLc,hLi,hProper.isClosedMap⟩
  obtain ⟨k,hk⟩ := line_std hEmb
  have hkp : k p=0 := by simpa [hL0] using hk 0
  let A : Set ℂ := k.symm '' upperHP
  let Lower : Set ℂ := {z|z.im<0}
  let B : Set ℂ := k.symm '' Lower
  have hA : ∀ z,z∈A↔0<(k z).im := by
    intro z
    constructor
    · rintro ⟨w,hw,rfl⟩;rw [k.apply_symm_apply];exact hw
    · intro hz;exact ⟨k z,hz,k.symm_apply_apply _⟩
  have hB : ∀ z,z∈B↔(k z).im<0 := by
    intro z
    constructor
    · rintro ⟨w,hw,rfl⟩;rw [k.apply_symm_apply];exact hw
    · intro hz;exact ⟨k z,hz,k.symm_apply_apply _⟩
  have hAo : IsOpen A := k.symm.isOpenMap _ (isOpen_lt continuous_const continuous_im)
  have hBo : IsOpen B := k.symm.isOpenMap _ (isOpen_lt continuous_im continuous_const)
  have hDis : Disjoint A B := disjoint_left.mpr (fun z h₁ h₂=>not_lt_of_ge ((hA z).mp h₁).le ((hB z).mp h₂))
  have hAB : K\{p}⊆A∪B := by
    intro z hz
    have hneq : (k z).im≠0 := by
      intro he
      have hreal : k z=((k z).re:ℂ) := by apply Complex.ext <;> simp [he]
      have hLz : L ((k z).re)=z := k.injective ((hk _).trans hreal.symm)
      by_cases h0 : (k z).re=0
      · exact hz.2 (by rw [←hLz,h0,hL0];rfl)
      · exact hLK h0 (hLz.symm ▸ hz.1)
    rcases lt_or_gt_of_ne hneq with h|h
    · exact Or.inr ((hB z).mpr h)
    · exact Or.inl ((hA z).mpr h)
  have hside : K\{p}⊆A∨K\{p}⊆B := by
    by_cases he : (K\{p}∩A).Nonempty
    · exact Or.inl (hNC.subset_left_of_subset_union hAo hBo hDis hAB he)
    · exact Or.inr fun z hz=>(hAB hz).resolve_left (fun h=>he ⟨z,hz,h⟩)
  have finish (W : Set ℂ) (hW : Convex ℝ W) (hWcl : ∀ t : ℝ,(t:ℂ)∈closure W)
      (hWK : k.symm '' W⊆Kᶜ) : False := by
    let D := k.symm '' W
    have hpD : p∈closure D := by
      have he := mem_closure_image k.symm.continuous.continuousAt (hWcl 0)
      simpa [D,show k.symm (0:ℂ)=p from k.symm_apply_eq.mpr hkp.symm] using he
    have hLD (t : ℝ) : L t∈closure D := by
      have he := mem_closure_image k.symm.continuous.continuousAt (hWcl t)
      simpa [D,show k.symm (t:ℂ)=L t from k.symm_apply_eq.mpr (hk t).symm] using he
    have hApp : TauCeti.IsPreconnectedApproachAt D p := by
      have e := (hW.isPreconnectedApproachAt (0:ℂ)).image
        k.symm.continuous.continuousAt k.symm.continuous.continuousOn
        k.continuous.continuousAt (k.apply_symm_apply _) (fun z _=>k.apply_symm_apply _)
      simpa [D,show k.symm (0:ℂ)=p from k.symm_apply_eq.mpr hkp.symm] using e
    obtain ⟨q,hq,hDir⟩ := unique_direction_of_connected_approach E hK hp hWK hpD hApp
    have hAlong (γ : ℝ→ℂ) (hc : Continuous γ) (hγ0 : γ 0=p)
        (hγD : ∀ t>0,γ t∈closure D) (hγK : ∀ t>0,γ t∈Kᶜ) :
        Tendsto (θ∘γ) (𝓝[>] (0:ℝ)) (𝓝 q) := by
      apply Metric.tendsto_nhdsWithin_nhds.mpr
      intro ε hε
      obtain ⟨δ,hδ,hde⟩ := Metric.tendsto_nhdsWithin_nhds.mp hDir (ε/2) (half_pos hε)
      have hγlim : Tendsto γ (𝓝 (0:ℝ)) (𝓝 p) := by rw [←hγ0];exact hc.continuousAt
      have he : γ ⁻¹' ball p δ∈𝓝 (0:ℝ) := hγlim.eventually (ball_mem_nhds p hδ)
      obtain ⟨r,hr,hγr⟩ := Metric.mem_nhds_iff.mp he
      refine ⟨r,hr,?_⟩
      intro t ht htd
      have hγb : γ t∈ball p δ := hγr htd
      have hCL : γ t∈closure (D∩ball p δ) := by
        rw [mem_closure_iff_nhds]
        intro O hO
        obtain ⟨w,hw,hw'⟩ := mem_closure_iff_nhds.mp (hγD t ht) _
          (inter_mem hO (isOpen_ball.mem_nhds hγb))
        exact ⟨w,hw.1,hw',hw.2⟩
      have hCL' := mem_closure_image (E.theta_diff.continuousOn.continuousAt
        (hK.isClosed.isOpen_compl.mem_nhds (hγK t ht))) hCL
      have hsub : θ '' (D∩ball p δ)⊆closedBall q (ε/2) := by
        rintro w ⟨z,hz,rfl⟩
        exact mem_closedBall.mpr (hde hz.1 hz.2).le
      exact ((mem_closedBall.mp (closure_minimal hsub isClosed_closedBall hCL')).trans_lt (half_lt_self hε))
    have hVq := hAlong L hLc hL0 (fun t _=>hLD t) (fun t ht=>hLK ht.ne')
    have hUq := hAlong (L ∘ (fun t : ℝ => -t)) (hLc.comp continuous_neg) (by simpa using hL0)
      (fun t _=>hLD (-t)) (fun t ht=>hLK (ne_of_lt (neg_neg_of_pos ht)))
    have hVlim : Tendsto (θ ∘ L) (𝓝[>] (0:ℝ)) (𝓝 v) := by
      have h := ((by fun_prop : Continuous (fun t : ℝ=>((1+t:ℝ):ℂ)*v)).tendsto (0:ℝ)).mono_left (show 𝓝[>] (0:ℝ)≤𝓝 (0:ℝ) from nhdsWithin_le_nhds)
      refine (by simpa using h : Tendsto _ (𝓝[>] (0:ℝ)) (𝓝 v)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa [Function.comp_def] using (hθpos ht).symm
    have hUlim : Tendsto (θ ∘ (L ∘ (fun t : ℝ => -t))) (𝓝[>] (0:ℝ)) (𝓝 u) := by
      have h := ((by fun_prop : Continuous (fun t : ℝ=>((1+t:ℝ):ℂ)*u)).tendsto (0:ℝ)).mono_left (show 𝓝[>] (0:ℝ)≤𝓝 (0:ℝ) from nhdsWithin_le_nhds)
      refine (by simpa using h : Tendsto _ (𝓝[>] (0:ℝ)) (𝓝 u)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using (hθneg (neg_neg_of_pos ht)).symm
    exact huv ((tendsto_nhds_unique hUlim hUq).trans (tendsto_nhds_unique hVlim hVq).symm)
  rcases hside with hAll|hAll
  · apply finish Lower ((convex_Iio (0:ℝ)).linear_preimage Complex.imLm)
    · intro t
      have h : Tendsto (fun s : ℝ=>(t:ℂ)-s*I) (𝓝[>] (0:ℝ)) (𝓝[Lower] (t:ℂ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
        · simpa using ((by fun_prop : Continuous (fun s : ℝ=>(t:ℂ)-s*I)).tendsto (0:ℝ)).mono_left (show 𝓝[>] (0:ℝ)≤𝓝 (0:ℝ) from nhdsWithin_le_nhds)
        · filter_upwards [self_mem_nhdsWithin] with s hs;simpa [Lower] using hs
      exact mem_closure_iff_nhdsWithin_neBot.mpr h.neBot
    · intro z hz hzK
      have hzB : z∈B := hz
      have hn : z≠p := fun e=>by rw [e,hB,hkp,zero_im] at hzB;exact (lt_irrefl _ hzB)
      exact disjoint_left.mp hDis (hAll ⟨hzK,hn⟩) hzB
  · apply finish upperHP ((convex_Ioi (0:ℝ)).linear_preimage Complex.imLm)
    · intro t;exact mem_closure_iff_nhdsWithin_neBot.mpr (hp_real_neBot t)
    · intro z hz hzK
      have hzA : z∈A := hz
      have hn : z≠p := fun e=>by rw [e,hA,hkp,zero_im] at hzA;exact (lt_irrefl _ hzA)
      exact disjoint_left.mp hDis hzA (hAll ⟨hzK,hn⟩)

end GeneralMultibrot.CanonicalFullContinuum
