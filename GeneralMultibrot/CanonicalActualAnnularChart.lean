/-
Private general-degree Multibrot. Actual marked annular charts (vertical
convention) for every ordinary one-hole physical domain. The exact complete
fiber group, peripheral windings, all lower restrictions and low-end
exhaustion are derived. This connects canonical physical geometry to the
annular width comparisons, without LC or a separate annulus theorem.
-/
module
public import GeneralMultibrot.CanonicalSingleHoleFibers
public import GeneralMultibrot.CanonicalUniversalEndMarking

@[expose] public section
open Set Filter Topology Complex Metric Function Bornology
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.CanonicalQuadCore
open GeneralMultibrot.CanonicalIdeal (AF add_mem)
open GeneralMultibrot.BoundedUniversalCoverCore
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
open GeneralMultibrot.AnnularTurnLift (AnnularStripCover)
open GeneralMultibrot.AnnularMarking (WindingWitness strip_add_int_deck)
open GeneralMultibrot.ExteriorWinding (exterior)
open GeneralMultibrot.BoundedLocalBranches (strip_open strip_convex)

lemma rotate_to_horizontal {h : ℝ} : MapsTo (fun z : ℂ=>I*z) (verticalStrip h) (S h) :=
  fun z hz=>by change 0<(I*z).im ∧ (I*z).im<h; simpa [mul_im,verticalStrip] using hz
lemma rotate_to_vertical {h : ℝ} : MapsTo (fun z : ℂ=>-I*z) (S h) (verticalStrip h) :=
  fun z hz=>by change 0<(-I*z).re ∧ (-I*z).re<h; simpa [mul_re,S,verticalStrip] using hz

/-- Genuine annular strip chart on a whole one-hole ring. The designated
vertical deck transformation has exactly +1 winding about every point
of the inner continuum. -/
theorem actual_annular_chart {U K : Set ℂ} (hU : IsOpen U)
    (hUs : IsSimplyConnected U) (hUb : IsBounded U) (hK : IsCompact K)
    (hKc : IsPreconnected K) (hKf : IsPreconnected Kᶜ) (hKn : K.Nontrivial)
    (hKU : K⊆U) :
    ∃ R h, AnnularStripCover h (U\K) R ∧
      (∀ y∈U\K,∃ z∈verticalStrip h,R z=y) ∧
      (∀ z∈verticalStrip h,∀ w∈verticalStrip h,R z=R w→∃ n : ℤ,w=z+(n:ℂ)*I) ∧
      (∀ a∈K,∀ s∈verticalStrip h,∃ L, WindingWitness (fun t : ℝ=>R (s+(t:ℂ)*I)) a 1 L) ∧
      (∀ O∈𝓝ˢ K,∃ ε>0,∀ z∈verticalStrip h,z.re<ε→R z∈O) ∧
      (∀ t>0,∃ O∈𝓝ˢ K,O∩(U\K)⊆R '' verticalStrip (min t h)) := by
  let Y := U\K
  have hY : IsOpen Y := hU.sdiff hK.isClosed
  have hYb : IsBounded Y := hUb.subset sdiff_subset
  obtain ⟨φ,θ,E⟩ := exterior_pair_exists hK hKc hKf hKn
  have hYc := E.conn_sdiff hK.isClosed hU hUs.isPathConnected.isConnected.isPreconnected hKU
  obtain ⟨ρ,C⟩ := physical_inner_collar (Y:=Y) E (fun _ hz=>hz.2) hYb ⟨U,hU,hKU,subset_rfl⟩
  obtain ⟨p,B,_,ps⟩ := bounded_cover hY hYb hYc (C.maps (vertical_middle C.rho_pos))
  obtain ⟨P,h,W⟩ := exists_universal_end hY B ps C
  let A := W.af
  have hh := A.h_pos
  have D : DCov (S h) P Y := ⟨A.diff,A.maps,A.deriv_ne,
    fun f fd fm a ha b hb he=>A.lift _ isOpen_ball (convex_ball _ _) f fd fm a ha b hb he⟩
  let R : ℂ→ℂ := fun z=>P (I*z)
  have Dr : DCov (verticalStrip h) (fun z=>I*z) (S h) := DCov.of_inv
    (strip_open h) (by fun_prop) (by fun_prop) rotate_to_horizontal rotate_to_vertical
    (fun z _=>by linear_combination (-z)*I_sq) (fun z _=>by linear_combination (-z)*I_sq)
  have C' : DCov (verticalStrip h) R Y := D.comp (isOpen_S h) (strip_open h) Dr
  have Cp : ∀ z∈verticalStrip h,R (z+I)=R z := fun z hz=>by
    change P (I*(z+I))=P (I*z)
    rw [show I*(z+I)=I*z+(-1:ℤ) by push_cast; linear_combination I_sq]
    exact A.per (rotate_to_horizontal hz) (-1)
  have Cr : AnnularStripCover h Y R :=
    ⟨hh,C'.maps,C'.isCov (strip_open h) hY,C'.diff,C'.der,Cp⟩
  have hf := single_hole_fibers hU hUs hUb hK hKU hKn.nonempty E W
  refine ⟨R,h,Cr,?_,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := A.surj y hy
    refine ⟨-I*z,rotate_to_vertical hz,?_⟩
    dsimp [R]
    congr 1
    linear_combination (-z)*I_sq
  · intro z hz w hw he
    obtain ⟨n,hn⟩ := hf _ (rotate_to_horizontal hz) _ (rotate_to_horizontal hw) he
    refine ⟨-n,?_⟩
    push_cast
    linear_combination (-I)*hn + (w-z)*I_sq
  · intro a ha s hs
    obtain ⟨lam,hlam,hinf⟩ := E.phi_norm
    obtain ⟨M,Md,Me,Mp⟩ := exterior_log_increment E.phi_diff
      (fun z hz e=>E.phi_maps hz (e ▸ ha)) hlam hinf
    obtain ⟨l,ld,le,lp⟩ := W.log_mark
    have lm : MapsTo l (S h) half := fun z hz=>by
      have e := E.theta_maps (A.maps hz).2
      change 1<‖θ (P z)‖ at e
      rwa [← le _ hz,norm_exp,Real.one_lt_exp_iff] at e
    have hM : ∀ z∈S h,exp (M (l z))=P z-a := fun z hz=>by
      rw [Me _ (lm hz),le _ hz,E.right _ (A.maps hz).2]
    let L : ℝ→ℂ := fun t=>M (l (I*(s+(t:ℂ)*I)))
    have hpath : ∀ t : ℝ,s+(t:ℂ)*I∈verticalStrip h := fun t=>by
      simpa [verticalStrip,add_re,mul_re] using hs
    refine ⟨L,?_,fun t ht=>hM _ (rotate_to_horizontal (hpath t)),?_⟩
    · dsimp [L]
      exact (Md.continuousOn.comp ld.continuousOn lm).comp (by fun_prop)
        (fun t _=>rotate_to_horizontal (hpath t))
    · dsimp [L]
      simp only [ofReal_one,ofReal_zero,zero_mul,add_zero,one_mul,Nat.cast_one]
      have e : I*(s+I)=I*s+(-1:ℤ) := by push_cast; linear_combination I_sq
      rw [e,log_period_int lp (rotate_to_horizontal hs)]
      push_cast
      have hh : l (I*s)-(-1)*(2*π*I)=l (I*s)+2*π*I := by ring
      rw [hh,Mp _ (lm (rotate_to_horizontal hs))]
  · intro O hO
    obtain ⟨ε,hε,hL⟩ := A.low O hO
    exact ⟨ε,hε,fun z hz hzr=>hL _ (rotate_to_horizontal hz) (by simpa [mul_im] using hzr)⟩
  · intro t ht
    obtain ⟨O,hO,hOnto⟩ := W.onto t ht
    refine ⟨O,hO,fun y hy=>?_⟩
    obtain ⟨z,hz,he⟩ := hOnto hy
    refine ⟨-I*z,rotate_to_vertical hz,?_⟩
    dsimp [R]
    rw [show I*(-I*z)=z by linear_combination (-z)*I_sq,he]

/-- An actual complete cyclic annular chart restricts to every lower collar.
The preimage equality follows from complete fibers, not a chosen local
branch; no geometric boundary extension is required. -/
theorem genuine_low_annular_chart {Y : Set ℂ} {P : ℂ→ℂ} {h k : ℝ}
    (A : AnnularStripCover h Y P) (hY : IsOpen Y) (hk : 0<k) (hkh : k≤h)
    (fib : ∀ z∈verticalStrip h,∀ w∈verticalStrip h,P z=P w→∃ n : ℤ,w=z+(n:ℂ)*I) :
    AnnularStripCover k (P '' verticalStrip k) P := by
  have hs : verticalStrip k⊆verticalStrip h := fun z hz=>⟨hz.1,hz.2.trans_le hkh⟩
  have himg : P '' verticalStrip k⊆Y := image_subset_iff.mpr (A.maps.mono_left hs)
  have he : verticalStrip h ∩ P⁻¹'(P '' verticalStrip k)=verticalStrip k := by
    ext z; constructor
    · rintro ⟨hz,hw,hws,hq⟩
      obtain ⟨n,hn⟩ := fib _ (hs hws) z hz hq
      rw [hn]; exact strip_add_int_deck hws n
    · exact fun hz=>⟨hs hz,mem_image_of_mem P hz⟩
  have hO : IsOpen (P '' verticalStrip k) := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨z,hz,rfl⟩
    have hd := (A.holo.analyticAt ((strip_open h).mem_nhds (hs hz))).hasStrictDerivAt
    rw [← hd.map_nhds_eq (A.deriv_ne _ (hs hz))]
    exact image_mem_map ((strip_open k).mem_nhds hz)
  have D := DCov.of_cov (strip_open h) A.holo A.maps A.cover
  have B := D.restr himg
  rw [he] at B
  exact ⟨hk,B.maps,B.isCov (strip_open k) hO,B.diff,B.der,fun z hz=>A.period _ (hs hz)⟩

end GeneralMultibrot.CanonicalFullContinuum
