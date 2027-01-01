/-
Private general-degree Multibrot.
Hopf turning argument for a genuine marked annular cover of a full
compact continuum. Compared to Kurik's CoreAA, the escaping path is here
constructed solely using connectedness of the actual complement and
compactness, without a boundary extension of its Riemann map.
The physical winding -1 of the actual positively parameterized strip's
inner collar around the marked hole is the only signed marking input.
-/
module
public import GeneralMultibrot.CanonicalHopfTurns

@[expose] public section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real
namespace GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalStripAutomorphism
open GeneralMultibrot.CanonicalWinding GeneralMultibrot.CanonicalIdeal

/-- A true annular inner cover around a full compact hole with physical
winding -1 has exactly derivative-log turn -1. A regular collar, not
local connectivity or any continuous boundary extension, suffices. -/
theorem inner_turn_of_physical_marking {K Y : Set ℂ} {R : ℂ → ℂ} {h : ℝ}
    (hK : IsCompact K) (hfull : IsPreconnected Kᶜ)
    (A : AF Y (𝓝ˢ K) R h) (hav : ∀ z ∈ S h, R z ∉ K)
    (hw : ∀ y : ℝ, 0 < y → y < h → ∀ q ∈ K,
      wind (fun t : ℝ => R (t + y * I)) q = -1) :
    Turn R h (-1) := by
  have hh := A.h_pos
  have hd := A.diff
  have hp := A.period
  have hne := A.deriv_ne
  obtain ⟨ε₀,hε₀,hI⟩ := A.inj
  let δ := min ε₀ (h/2)
  have hδ0 : 0 < δ := lt_min hε₀ (half_pos hh)
  have hδ : δ ≤ h := (min_le_right _ _).trans (by linarith)
  have hi : ∀ z ∈ S δ, ∀ w ∈ S δ, R z = R w → ∃ n : ℤ, w = z+n :=
    fun z hz w hw he => hI z (S_mono hδ hz) w (S_mono hδ hw)
      (hz.2.trans_le (min_le_left _ _)) (hw.2.trans_le (min_le_left _ _)) he
  have hlow : ∀ O, IsOpen O → K ⊆ O → ∃ ε > 0, ∀ z ∈ S h, z.im < ε → R z ∈ O :=
    fun O hO hKO => A.low O (hO.mem_nhdsSet.mpr hKO)
  set y₂ := δ / 2 with hy₂
  have y20 : 0 < y₂ := by positivity
  have y2h : y₂ < h := by linarith
  have cur : ∀ {y : ℝ}, 0 < y → y < h →
      ContinuousOn (fun t : ℝ => R (t + y * I)) (Icc 0 1) ∧
      (fun t : ℝ => R (t + y * I)) 0 = (fun t : ℝ => R (t + y * I)) 1 := by
    intro y k1 k2
    refine ⟨(hd.continuousOn.comp_continuous (f:=fun t : ℝ => (t:ℂ)+y*I)
      (by fun_prop) fun t => line_mem k1 k2 t).continuousOn,?_⟩
    beta_reduce
    rw [← hp _ (line_mem k1 k2 0)]; congr 1; push_cast; ring
  set q := R (y₂ * I) with hq
  have hyS : ∀ {y : ℝ}, 0 < y → y < h → (y * I : ℂ) ∈ S h :=
    fun k1 k2 => by simpa using line_mem k1 k2 0
  have hqK : q ∉ K := hav _ (hyS y20 y2h)
  obtain ⟨B,hB⟩ := hK.isBounded.exists_norm_le
  let a : ℂ := ((|B|+2:ℝ):ℂ)
  have ha : |B|+1 < ‖a‖ := by
    dsimp [a]
    rw [norm_real,Real.norm_of_nonneg (by positivity)]
    linarith
  have haK : a ∉ K := fun hak => by linarith [hB a hak,le_abs_self B]
  have hpconn : IsPathConnected Kᶜ :=
    (hK.isClosed.isOpen_compl.isConnected_iff_isPathConnected).mp
      ⟨⟨q,hqK⟩,hfull⟩
  obtain ⟨γ,hγ⟩ := hpconn.joinedIn q hqK a haK
  let Γ : Set ℂ := Set.range γ
  have hΓc : IsCompact Γ := isCompact_range γ.continuous
  have hΓcn : IsPreconnected Γ := isPreconnected_range γ.continuous
  have hΓK : Disjoint Γ K := disjoint_left.mpr fun x hx hk => by
    obtain ⟨t,rfl⟩ := hx
    exact hγ t hk
  have hqΓ : q ∈ Γ := ⟨0,by simp⟩
  have haΓ : a ∈ Γ := ⟨1,by simp⟩
  obtain ⟨ε,hε,hεR⟩ := hlow (Γᶜ ∩ ball 0 (|B|+1))
    (hΓc.isClosed.isOpen_compl.inter isOpen_ball) fun k hk =>
      ⟨fun h => disjoint_left.mp hΓK h hk,
       mem_ball_zero_iff.mpr (by linarith [hB k hk,le_abs_self B])⟩
  set y₁ := min (ε/2) (y₂/2) with hy₁
  have y10 : 0 < y₁ := by positivity
  have y12 : y₁ < y₂ := (min_le_right _ _).trans_lt (by linarith)
  have y1ε : y₁ < ε := (min_le_left _ _).trans_lt (by linarith)
  have cz := cur y10 (y12.trans y2h)
  have w2 : wind (fun t : ℝ => R (t + y₁ * I)) q = 0 := by
    have hon : ∀ t : ℝ, R (t+y₁*I) ∈ Γᶜ ∩ ball 0 (|B|+1) :=
      fun t => hεR _ (line_mem y10 (y12.trans y2h) t) (by simpa using y1ε)
    rw [wind_const cz.1 cz.2 hΓcn (fun x hx t _ e => (hon t).1 (e ▸ hx)) hqΓ haΓ]
    exact wind_far cz.1 cz.2 fun t _ => (mem_ball_zero_iff.mp (hon t).2).trans ha
  have w1 : wind (fun t : ℝ => R (t + y₂ * I)) (R (y₁ * I)) = -1 := by
    set B₁ : Set ℂ := (fun y : ℝ => R (y * I)) '' Ioc 0 y₁ with hB₁
    have hBcn : IsPreconnected B₁ := isPreconnected_Ioc.image _
      (hd.continuousOn.comp (by fun_prop) fun y hy => hyS hy.1 (by linarith [hy.2]))
    obtain ⟨k,hk,hkB⟩ : ∃ k ∈ K, k ∈ closure B₁ := by
      by_contra! hcon
      obtain ⟨ε',hε',h1⟩ := hlow (closure B₁)ᶜ isClosed_closure.isOpen_compl hcon
      have k0 : 0 < min (ε'/2) y₁ := by positivity
      exact h1 _ (hyS k0 (by linarith [min_le_right (ε'/2) y₁]))
        (by simpa using Or.inl hε') (subset_closure ⟨_,⟨k0,min_le_right _ _⟩,rfl⟩)
    have hBk : IsPreconnected (insert k B₁) :=
      hBcn.subset_closure (subset_insert _ _) (insert_subset hkB subset_closure)
    have cz2 := cur y20 y2h
    rw [wind_const cz2.1 cz2.2 hBk ?_
      (mem_insert_of_mem _ ⟨y₁,⟨y10,le_rfl⟩,rfl⟩) (mem_insert _ _),
      hw y₂ y20 y2h k hk]
    rintro x (rfl | ⟨y,hy,rfl⟩) t _ e
    · exact hav _ (line_mem y20 y2h t) (e ▸ hk)
    · obtain ⟨n,hn⟩ := hi _ (line_mem y20 (by linarith) t) _
        (by simpa using line_mem hy.1 (by linarith [hy.2]) 0) e
      have := congrArg Complex.im hn
      simp at this; linarith [hy.2]
  have := turn_of_wind hh hd hp hne y10 (y12.trans y2h)
  rwa [two_point hd hp hne hδ hi y10 y12 (by linarith),w1,w2,add_zero] at this

end GeneralMultibrot.CanonicalCoreArea
