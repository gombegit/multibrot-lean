/-
Private general-degree Multibrot. Actual harmonic condenser potential of
an arbitrary bounded simply connected plane domain and a nontrivial full
compact connected inner continuum. Local real-part charts, continuity at
both entire boundary sets and strict interior bounds are conclusions from
actual cyclic strip fibers; no boundary regularity is assumed.
-/
module
public import GeneralMultibrot.CanonicalSingleHoleFibers

@[expose] public section
open Set Filter Topology Complex Metric Function Bornology
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal (AF)
open GeneralMultibrot.CanonicalCoreArea (compact_band)
open GeneralMultibrot.ExteriorWinding (exterior)

/-- Global harmonic separator (locally the real part of a holomorphic
function) for the actual open ring U\K. In particular continuity holds
on the full closure of U, not on a prime-end compactification only. -/
theorem actual_single_hole_separator {U K : Set ℂ} (hU : IsOpen U)
    (hUs : IsSimplyConnected U) (hUb : IsBounded U) (hK : IsCompact K)
    (hKc : IsPreconnected K) (hKf : IsPreconnected Kᶜ) (hKn : K.Nontrivial)
    (hKU : K⊆U) :
    ∃ u : ℂ→ℝ, ContinuousOn u (closure U) ∧ (∀ z∈K,u z=0) ∧
      (∀ z∈frontier U,u z=1) ∧ (∀ z∈U\K,0<u z ∧ u z<1) ∧
      ∀ z∈U\K,∃ O : Set ℂ,IsOpen O ∧ z∈O ∧ O⊆U\K ∧
        ∃ F : ℂ→ℂ,DifferentiableOn ℂ F O ∧ ∀ x∈O,u x=(F x).re := by
  classical
  let Y := U\K
  have hY : IsOpen Y := hU.sdiff hK.isClosed
  have hYb : IsBounded Y := hUb.subset sdiff_subset
  obtain ⟨φ,θ,E⟩ := exterior_pair_exists hK hKc hKf hKn
  have hYc := E.conn_sdiff hK.isClosed hU hUs.isPathConnected.isConnected.isPreconnected hKU
  obtain ⟨ρ,C⟩ := physical_inner_collar (Y:=Y) E (fun _ hz=>hz.2) hYb ⟨U,hU,hKU,subset_rfl⟩
  have hYne : Y.Nonempty := ⟨_,C.maps (vertical_middle C.rho_pos)⟩
  obtain ⟨y,hy⟩ := hYne
  obtain ⟨p,B,_,ps⟩ := bounded_cover hY hYb hYc hy
  obtain ⟨P,h,W⟩ := exists_universal_end hY B ps C
  have A := W.af
  have hh := A.h_pos
  have hf := single_hole_fibers hU hUs hUb hK hKU hKn.nonempty E W
  let G : ℂ→ℂ := fun z => if hz : z∈Y then Classical.choose (A.surj z hz) else 0
  have Gm (z : ℂ) (hz : z∈Y) : G z∈S h := by
    dsimp [G]; rw [dif_pos hz]; exact (Classical.choose_spec (A.surj z hz)).1
  have GP (z : ℂ) (hz : z∈Y) : P (G z)=z := by
    dsimp [G]; rw [dif_pos hz]; exact (Classical.choose_spec (A.surj z hz)).2
  let u : ℂ→ℝ := fun z=>if z∈K then 0 else if z∈Y then (G z).im/h else 1
  have uK : ∀ z∈K,u z=0 := fun z hz=>if_pos hz
  have uOut : ∀ z∉U,u z=1 := fun z hz=>by
    dsimp [u]; rw [if_neg (fun he=>hz (hKU he)),if_neg (fun he=>hz he.1)]
  have uY : ∀ z∈Y,u z=(G z).im/h := fun z hz=>by
    dsimp [u]; rw [if_neg hz.2,if_pos hz]
  have uB : ∀ z∈Y,0<u z ∧ u z<1 := fun z hz=>by
    rw [uY z hz]
    exact ⟨div_pos (Gm _ hz).1 hh,(div_lt_one hh).mpr (Gm _ hz).2⟩
  have uP : ∀ z∈S h,u (P z)=z.im/h := fun z hz=>by
    rw [uY _ (A.maps hz)]
    obtain ⟨n,hn⟩ := hf z hz (G (P z)) (Gm _ (A.maps hz)) (GP _ (A.maps hz)).symm
    rw [hn]; simp
  have uLocal : ∀ z∈Y,∃ O : Set ℂ,IsOpen O ∧ z∈O ∧ O⊆Y ∧
      ∃ F : ℂ→ℂ,DifferentiableOn ℂ F O ∧ ∀ x∈O,u x=(F x).re := by
    intro z hz
    obtain ⟨s,hs,hsub⟩ := Metric.isOpen_iff.mp hY z hz
    obtain ⟨L,Ld,Lm,LP,_⟩ := A.lift (ball z s) isOpen_ball (convex_ball _ _)
      id differentiableOn_id hsub z (mem_ball_self hs) (G z) (Gm _ hz) (GP _ hz)
    let F : ℂ→ℂ := fun x=>-(I*L x)/(h:ℂ)
    refine ⟨ball z s,isOpen_ball,mem_ball_self hs,hsub,F,?_,fun x hx=>?_⟩
    · dsimp [F]; fun_prop
    · have he : P (L x)=x := LP x hx
      calc
        u x = u (P (L x)) := by rw [he]
        _ = (L x).im/h := uP _ (Lm hx)
        _ = (F x).re := by simp [F,div_ofReal_re,mul_re]
  have uBounds : ∀ z,0≤u z ∧ u z≤1 := fun z=>by
    by_cases h : z∈K
    · rw [uK _ h]; norm_num
    · by_cases hz : z∈U
      · have h' := uB _ ⟨hz,h⟩; exact ⟨h'.1.le,h'.2.le⟩
      · rw [uOut _ hz]; norm_num
  have inner : ∀ x∈K,ContinuousAt u x := by
    intro x hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    let t := ε*h/2
    have ht : 0<t := by dsimp [t]; positivity
    obtain ⟨O,hO,hOnto⟩ := W.onto t ht
    obtain ⟨O',hO',hKO',hO'O⟩ := mem_nhdsSet_iff_exists.mp hO
    obtain ⟨s,hs,hsub⟩ := Metric.isOpen_iff.mp (hO'.inter hU) x ⟨hKO' hx,hKU hx⟩
    refine ⟨s,hs,fun y hy=>?_⟩
    rw [uK _ hx,Real.dist_eq,sub_zero,abs_of_nonneg (uBounds y).1]
    by_cases hyK : y∈K
    · rwa [uK _ hyK]
    · have hy' := hsub (show y∈ball x s from hy)
      obtain ⟨z,hz,he⟩ := hOnto ⟨hO'O hy'.1,⟨hy'.2,hyK⟩⟩
      rw [← he,uP _ (S_mono (min_le_right _ _) hz)]
      apply (div_lt_iff₀ hh).mpr
      have hh' := hz.2.trans_le (min_le_left _ _)
      dsimp [t] at hh'
      nlinarith
  have outer : ∀ x∉U,ContinuousAt u x := by
    intro x hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    let t := h*(1-min (ε/2) (1/2))
    have ht0 : 0<t := by
      have h : min (ε/2) (1/2)<1 := (min_le_right _ _).trans_lt (by norm_num)
      dsimp [t]; positivity
    have hth : t<h := by
      dsimp [t]; have hm : 0<min (ε/2) (1/2) := lt_min (half_pos hε) (by norm_num)
      nlinarith
    obtain ⟨Q₀,Qc,hKQ,hQU⟩ := exists_compact_between hK hU hKU
    obtain ⟨η,hη,hLow⟩ := A.low (interior Q₀) (isOpen_interior.mem_nhdsSet.mpr hKQ)
    let δ := min (η/2) (t/2)
    have hδ : 0<δ := lt_min (half_pos hη) (half_pos ht0)
    have hδη : δ<η := (min_le_left _ _).trans_lt (by linarith)
    let Q₁ := P '' {z|δ≤z.im ∧ z.im≤t}
    have hQ₁c : IsCompact Q₁ := compact_band A hδ hth
    have hQ₁Y : Q₁⊆Y := by
      rintro _ ⟨z,hz,rfl⟩
      exact A.maps ⟨hδ.trans_le hz.1,hz.2.trans_lt hth⟩
    let Q := Q₀∪Q₁
    have hQc : IsCompact Q := Qc.union hQ₁c
    have hQU' : Q⊆U := union_subset hQU (hQ₁Y.trans sdiff_subset)
    have hxQ : x∉Q := fun h=>hx (hQU' h)
    obtain ⟨s,hs,hsub⟩ := Metric.isOpen_iff.mp hQc.isClosed.isOpen_compl x hxQ
    refine ⟨s,hs,fun y hy=>?_⟩
    have hyQ := hsub (show y∈ball x s from hy)
    rw [uOut _ hx,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (uBounds y).2),neg_sub]
    by_cases hyU : y∈U
    · have hyK : y∉K := fun e=>hyQ (Or.inl (interior_subset (hKQ e)))
      obtain ⟨z,hz,rfl⟩ := A.surj _ ⟨hyU,hyK⟩
      have hzt : t<z.im := by
        by_contra! h
        by_cases e : z.im<δ
        · exact hyQ (Or.inl (interior_subset (hLow _ hz (e.trans hδη))))
        · exact hyQ (Or.inr ⟨z,⟨not_lt.mp e,h⟩,rfl⟩)
      rw [uP _ hz]
      have he : t/h < z.im/h := (div_lt_div_iff_of_pos_right hh).mpr hzt
      have ht : t/h=1-min (ε/2) (1/2) := by dsimp [t]; field_simp
      rw [ht] at he
      linarith [min_le_left (ε/2) (1/2)]
    · rw [uOut _ hyU]; linarith
  have uc : Continuous u := continuous_iff_continuousAt.mpr fun x=>by
    by_cases hxK : x∈K
    · exact inner _ hxK
    · by_cases hxU : x∈U
      · obtain ⟨O,hO,hxO,_,F,Fd,Fu⟩ := uLocal x ⟨hxU,hxK⟩
        exact (continuous_re.continuousAt.comp (Fd.continuousOn.continuousAt (hO.mem_nhds hxO))).congr_of_eventuallyEq
          (by filter_upwards [hO.mem_nhds hxO] with y hy; exact Fu y hy)
      · exact outer _ hxU
  exact ⟨u,uc.continuousOn,uK,fun z hz=>uOut _ (by simpa [hU.interior_eq] using hz.2),uB,uLocal⟩

end GeneralMultibrot.CanonicalFullContinuum
