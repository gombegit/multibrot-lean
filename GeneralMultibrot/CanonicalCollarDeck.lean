/-
Private general-degree Multibrot.
Actual deck of a primitive marked physical collar, lifted to an actual
bounded disk universal cover. The translation is derived from the
physical collar lift, and absence of fixed points follows from the
normalized nonzero exterior coordinate, not an assumed deck model.
-/
module
public import GeneralMultibrot.CanonicalWinding
public import GeneralMultibrot.BoundedUniversalCoverCore
public import GeneralMultibrot.CanonicalStripAutomorphism

@[expose] public section
open Set Filter Topology Metric Function Complex
open scoped Real
noncomputable section
namespace GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.BoundedUniversalCoverCore
open GeneralMultibrot.CanonicalStripAutomorphism (Aut)
open GeneralMultibrot.CanonicalWinding
open GeneralMultibrot.CanonicalIdeal (local_lift_eq)

def vertical (ρ : ℝ) : Set ℂ := {ζ | 0 < ζ.re ∧ ζ.re < ρ}
lemma vertical_open (ρ : ℝ) : IsOpen (vertical ρ) := isOpen_Ioo.preimage continuous_re
lemma vertical_convex (ρ : ℝ) : Convex ℝ (vertical ρ) :=
  (convex_Ioo 0 ρ).linear_preimage Complex.reLm
lemma vertical_translate {ρ : ℝ} {ζ : ℂ} (hζ : ζ ∈ vertical ρ) :
    ζ+2*π*I ∈ vertical ρ := by simpa [vertical] using hζ
lemma vertical_middle {ρ : ℝ} (hρ : 0 < ρ) :
    ((ρ/2:ℝ):ℂ) ∈ vertical ρ := by
  simp only [vertical,mem_setOf_eq,ofReal_re]
  constructor <;> linarith

structure CollarDeck (p g : ℂ → ℂ) (ρ : ℝ) (T S Φ : ℂ → ℂ) : Prop where
  aut : Aut T S
  deckT : ∀ z ∈ ball (0:ℂ) 1, p (T z) = p z
  deckS : ∀ z ∈ ball (0:ℂ) 1, p (S z) = p z
  liftDiff : DifferentiableOn ℂ Φ (vertical ρ)
  maps : MapsTo Φ (vertical ρ) (ball 0 1)
  lift : ∀ ζ ∈ vertical ρ, p (Φ ζ) = g ζ
  eqv : ∀ ζ ∈ vertical ρ, Φ (ζ+2*π*I) = T (Φ ζ)
  nofixed : ∀ z ∈ ball (0:ℂ) 1, T z ≠ z

/-- An actual physical collar g admits a unique deck translation determined
by one primitive generator. The nonvanishing physical exterior coordinate
records that generator without any LC boundary extension. -/
theorem exists_collar_deck {Y : Set ℂ} (hY : IsOpen Y)
    {p g θ : ℂ → ℂ} (A : DCov (ball (0:ℂ) 1) p Y) {ρ : ℝ} (hρ : 0 < ρ)
    (gd : DifferentiableOn ℂ g (vertical ρ)) (gm : MapsTo g (vertical ρ) Y)
    (gp : ∀ ζ ∈ vertical ρ, g (ζ+2*π*I) = g ζ)
    (θc : ContinuousOn θ Y) (θn : ∀ w ∈ Y, θ w ≠ 0)
    (θg : ∀ ζ ∈ vertical ρ, θ (g ζ) = exp ζ)
    {a : ℂ} (ha : a ∈ ball (0:ℂ) 1)
    (hpa : p a = g ((ρ/2:ℝ):ℂ)) :
    ∃ T S Φ, CollarDeck p g ρ T S Φ := by
  classical
  let ζ₀ : ℂ := ((ρ/2:ℝ):ℂ)
  have hζ₀ : ζ₀ ∈ vertical ρ := vertical_middle hρ
  letI : ContractibleSpace (vertical ρ) := (vertical_convex ρ).contractibleSpace ⟨ζ₀,hζ₀⟩
  letI : LocallyPathConnectedSpace (vertical ρ) := (vertical_open ρ).locallyPathConnectedSpace
  let G : C(vertical ρ,Y) :=
    ⟨fun z => ⟨g z,gm z.2⟩,(continuousOn_iff_continuous_domRestrict.mp gd.continuousOn).subtype_mk _⟩
  obtain ⟨L,⟨hL0,hL⟩,_⟩ := (A.isCov isOpen_ball hY).existsUnique_continuousMap_lifts
    G ⟨ζ₀,hζ₀⟩ ⟨a,ha⟩ (Subtype.ext hpa)
  let Φ : ℂ → ℂ := fun z => if hz : z ∈ vertical ρ then (L ⟨z,hz⟩ : ℂ) else a
  have hΦeq (z : ℂ) (hz : z ∈ vertical ρ) : Φ z = (L ⟨z,hz⟩ : ℂ) := dite_eq_left hz
  have hΦc : ContinuousOn Φ (vertical ρ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp L.continuous).congr fun z => (hΦeq z z.2).symm
  have hΦm : MapsTo Φ (vertical ρ) (ball (0:ℂ) 1) :=
    fun z hz => by rw [hΦeq z hz]; exact (L _).2
  have hΦp : ∀ z ∈ vertical ρ, p (Φ z) = g z := fun z hz => by
    rw [hΦeq z hz]
    exact congrArg Subtype.val (congrFun hL ⟨z,hz⟩)
  have hΦd : DifferentiableOn ℂ Φ (vertical ρ) :=
    hol_lift (vertical_open ρ) isOpen_ball A.diff A.der hΦc hΦm gd hΦp
  have hz' := vertical_translate hζ₀
  have hbase : p (Φ (ζ₀+2*π*I)) = p (Φ ζ₀) := by
    rw [hΦp _ hz',hΦp _ hζ₀,gp _ hζ₀]
  obtain ⟨T,hTd,hTm,hTp,hT0⟩ := A.lift p A.diff A.maps _
    (hΦm hζ₀) _ (hΦm hz') hbase
  obtain ⟨S,hSd,hSm,hSp,hS0⟩ := A.lift p A.diff A.maps _
    (hΦm hz') _ (hΦm hζ₀) hbase.symm
  have hlocal : ∀ z ∈ ball (0:ℂ) 1, ∃ V, IsOpen V ∧ z ∈ V ∧ InjOn p V := by
    intro z hz
    have D := (A.diff.analyticAt (isOpen_ball.mem_nhds hz)).hasStrictDerivAt
    have e := D.hasStrictFDerivAt_equiv (A.der z hz)
    exact ⟨_,(e.toOpenPartialHomeomorph p).open_source,e.mem_toOpenPartialHomeomorph_source,
      (e.toOpenPartialHomeomorph p).injOn⟩
  have hST : ∀ z ∈ ball (0:ℂ) 1, S (T z) = z :=
    local_lift_eq (convex_ball (0:ℂ) 1).isPreconnected
      (hSd.continuousOn.comp hTd.continuousOn hTm) continuousOn_id
      (fun z hz => hlocal _ (hSm (hTm hz)))
      (fun z hz => by rw [hSp _ (hTm hz),hTp z hz])
      (hΦm hζ₀) (by rw [hT0,hS0])
  have hTS : ∀ z ∈ ball (0:ℂ) 1, T (S z) = z :=
    local_lift_eq (convex_ball (0:ℂ) 1).isPreconnected
      (hTd.continuousOn.comp hSd.continuousOn hSm) continuousOn_id
      (fun z hz => hlocal _ (hTm (hSm hz)))
      (fun z hz => by rw [hTp _ (hSm hz),hSp z hz])
      (hΦm hz') (by rw [hS0,hT0])
  have hshift : ∀ ζ ∈ vertical ρ, Φ (ζ+2*π*I) = T (Φ ζ) :=
    local_lift_eq (vertical_convex ρ).isPreconnected
      (hΦc.comp (by fun_prop) fun ζ hz => vertical_translate hz)
      (hTd.continuousOn.comp hΦc hΦm)
      (fun ζ hz => hlocal _ (hΦm (vertical_translate hz)))
      (fun ζ hz => by rw [hΦp _ (vertical_translate hz),hTp _ (hΦm hz),hΦp _ hz,gp _ hz])
      hζ₀ hT0.symm
  refine ⟨T,S,Φ,⟨hTd,hTm,hSd,hSm,hST,hTS⟩,hTp,hSp,hΦd,hΦm,hΦp,hshift,?_⟩
  intro z hz hfix
  have hid : ∀ w ∈ ball (0:ℂ) 1, T w = w :=
    local_lift_eq (convex_ball (0:ℂ) 1).isPreconnected hTd.continuousOn
      continuousOn_id (fun w hw => hlocal _ (hTm hw)) hTp hz hfix
  have : ContractibleSpace (ball (0:ℂ) 1) :=
    (convex_ball (0:ℂ) 1).contractibleSpace ⟨0,mem_ball_self one_pos⟩
  have hsc : IsSimplyConnected (ball (0:ℂ) 1) :=
    (inferInstance : SimplyConnectedSpace (ball (0:ℂ) 1))
  obtain ⟨M,hMc,hMe⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_ball
    (g:=fun w => θ (p w)) (θc.comp A.diff.continuousOn A.maps)
    (by rintro ⟨w,hw,he⟩; exact θn _ (A.maps hw) he)
  have he : ∀ ζ ∈ vertical ρ, exp (M (Φ ζ)) = exp ζ := fun ζ hz => by
    have he' := hMe (hΦm hz)
    change exp (M (Φ ζ)) = θ (p (Φ ζ)) at he'
    rw [hΦp _ hz,θg _ hz] at he'
    exact he'
  have hcomp := log_unique (vertical_convex ρ).isPreconnected
    (hMc.comp hΦc hΦm) continuousOn_id he hζ₀ hz'
  simp only [Function.comp_apply,id_eq] at hcomp
  rw [hshift _ hζ₀,hid _ (hΦm hζ₀)] at hcomp
  have hn : (2*π*I:ℂ) ≠ 0 := two_pi_I_ne_zero
  exact hn (by linear_combination -hcomp)

end GeneralMultibrot.CanonicalDeckStrip
