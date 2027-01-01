/-
Degree-independent filled-neighborhood pullback, adapted from
Kaarel Kurik, mandelbrot-mlc, MLC/PullB.lean, pinned commit
1927e00ddc59c199d6968d699b3ab8f20c5e8296 (Apache 2.0).

The key point is that the raw angular-strip-plus-landing-disk region
need not have Jordan boundary. Filling it from outside creates a
full bounded target. A closed compactly contained subset that captures
the raw preimage forces the entire filled preimage compactly inside.
-/
module
public import GeneralMultibrot.ActualMarkedPreimageIsolation
public import GeneralMultibrot.TauCeti.Topology.Frontier
public import GeneralMultibrot.TauCeti.Topology.FilledHull

@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot
open Classical
namespace GeneralMultibrot.ActualFilledTargetPullback

set_option maxHeartbeats 1500000

/-- Controlled filling of a connected bounded physical raw domain. -/
structure RawFill (D N : Set ℂ) (y : ℂ) (ρ : ℝ) : Prop where
  rawOpen : IsOpen D
  rawConnected : IsPreconnected D
  root : y ∈ D
  outsideComponent : ∃ p ∈ Dᶜ, N = connectedComponentIn Dᶜ p
  outsideDisk : ∀ z : ℂ, ρ ≤ ‖z‖ → z ∈ N

/-- Filled target component of the actual raw region. -/
noncomputable def target (N : Set ℂ) (y : ℂ) : Set ℂ := connectedComponentIn Nᶜ y

theorem exists_rawFill {D : Set ℂ} (hD : IsOpen D) (hDc : IsPreconnected D)
    (hDb : Bornology.IsBounded D) {y : ℂ} (hy : y ∈ D) :
    ∃ N : Set ℂ, ∃ ρ : ℝ, RawFill D N y ρ := by
  obtain ⟨R,hR⟩ := hDb.exists_norm_le
  let r := max 0 R
  let p : ℂ := (r+1:ℝ)
  have hp : r < ‖p‖ := by
    rw [show ‖p‖=r+1 by dsimp [p]; rw [norm_real,Real.norm_of_nonneg]; positivity]
    linarith
  have hE : {z : ℂ | r < ‖z‖} ⊆ Dᶜ := by
    intro z hz hzd
    exact (not_lt_of_ge ((hR z hzd).trans (le_max_right _ _))) hz
  let N := connectedComponentIn Dᶜ p
  have hEN : {z : ℂ | r < ‖z‖} ⊆ N :=
    (exterior_preconnected r (le_max_left _ _)).subset_connectedComponentIn hp hE
  exact ⟨N,r+1,⟨hD,hDc,hy,⟨p,hE hp,rfl⟩,fun z hz => hEN (by change r < ‖z‖; linarith)⟩⟩

namespace RawFill
variable {D N : Set ℂ} {y : ℂ} {ρ : ℝ} (h : RawFill D N y ρ)
include h

theorem outside_subset : N ⊆ Dᶜ := by
  obtain ⟨p,_,rfl⟩ := h.outsideComponent
  exact connectedComponentIn_subset _ _

theorem outside_closed : IsClosed N := by
  obtain ⟨p,hp,rfl⟩ := h.outsideComponent
  refine isClosed_of_closure_subset fun z hz => ?_
  have h1 : IsPreconnected (insert z (connectedComponentIn Dᶜ p)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hz subset_closure)
  have h2 : z ∈ Dᶜ := closure_minimal (connectedComponentIn_subset _ _) h.rawOpen.isClosed_compl hz
  exact h1.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hp))
    (insert_subset h2 (connectedComponentIn_subset _ _)) (mem_insert _ _)

theorem outside_preconnected : IsPreconnected N := by
  obtain ⟨p,_,rfl⟩ := h.outsideComponent
  exact isPreconnected_connectedComponentIn

theorem outside_maximal {T : Set ℂ} (hT : IsPreconnected T) (hTD : T ⊆ Dᶜ)
    (hne : (T ∩ N).Nonempty) : T ⊆ N := by
  obtain ⟨p,_,rfl⟩ := h.outsideComponent
  obtain ⟨x,hx,hxN⟩ := hne
  rw [connectedComponentIn_eq hxN]
  exact hT.subset_connectedComponentIn hx hTD

theorem outside_unbounded : ¬ Bornology.IsBounded N := fun hb => by
  obtain ⟨r,hr⟩ := hb.exists_norm_le
  have h1 := hr ((|ρ|+|r|+1:ℝ):ℂ) (h.outsideDisk _ (by
    rw [norm_real,Real.norm_of_nonneg (by positivity)]
    linarith [le_abs_self ρ,abs_nonneg r]))
  rw [norm_real,Real.norm_of_nonneg (by positivity)] at h1
  linarith [le_abs_self r,abs_nonneg ρ]

theorem raw_subset_target : D ⊆ target N y :=
  h.rawConnected.subset_connectedComponentIn h.root (fun _ hz hz' => h.outside_subset hz' hz)

theorem target_open : IsOpen (target N y) := h.outside_closed.isOpen_compl.connectedComponentIn

theorem target_bounded : Bornology.IsBounded (target N y) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨ρ,fun z hz => ?_⟩
  by_contra hlt
  exact connectedComponentIn_subset _ _ hz (h.outsideDisk z (le_of_lt (lt_of_not_ge hlt)))

theorem target_full : IsPreconnected (target N y)ᶜ := by
  have hconn : IsConnected N :=
    ⟨(by by_contra! hh; exact h.outside_unbounded (hh ▸ Bornology.isBounded_empty)),h.outside_preconnected⟩
  exact CutTopology.compl_comp_preconn h.outside_closed hconn y

/-- Every point outside the target belongs to a connected unbounded set
    outside it. Thus fullness here is actual, not a presumed property of
    a regularized Jordan neighborhood. -/
theorem outside_escape {x : ℂ} (hx : x ∉ target N y) :
    ∃ S : Set ℂ, x ∈ S ∧ IsPreconnected S ∧ S ⊆ (target N y)ᶜ ∧ ¬ Bornology.IsBounded S := by
  have hN : N ⊆ (target N y)ᶜ := fun z hz hz' => connectedComponentIn_subset _ _ hz' hz
  exact ⟨(target N y)ᶜ,hx,h.target_full,subset_rfl,fun hb => h.outside_unbounded (hb.subset hN)⟩

/-- The compact quasi-component separation needed for filling holes.
    This proof does not assume connected components of a closed complement
    are open or path connected. -/
theorem closed_raw_piece {u : ℂ} (hu : u ∈ Dᶜ) (huN : u ∉ N) :
    ∃ H : Set ℂ, u ∈ H ∧ IsClosed H ∧ H ⊆ Dᶜ ∧ Disjoint H N ∧
      ∃ O : Set ℂ, IsOpen O ∧ H = Dᶜ ∩ O := by
  let C : Set ℂ := Dᶜ ∩ closedBall 0 ρ
  have hCc : IsCompact C := (isCompact_closedBall _ _).inter_left h.rawOpen.isClosed_compl
  have huC : u ∈ C := ⟨hu,mem_closedBall_zero_iff.2 (by
    by_contra! h1; exact huN (h.outsideDisk u h1.le))⟩
  have : CompactSpace C := isCompact_iff_compactSpace.1 hCc
  have h1 : Disjoint (connectedComponent (⟨u,huC⟩ : C)) (Subtype.val ⁻¹' N) := by
    rw [disjoint_left]
    intro z hz hzN
    refine huN (h.outside_maximal
      (T := Subtype.val '' connectedComponent (⟨u,huC⟩ : C))
      (isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn) ?_
      ⟨z,⟨z,hz,rfl⟩,hzN⟩ ⟨_,mem_connectedComponent,rfl⟩)
    rintro _ ⟨w,_,rfl⟩
    exact w.2.1
  rw [connectedComponent_eq_iInter_isClopen] at h1
  have h2 : IsCompact (Subtype.val ⁻¹' N : Set C) := (h.outside_closed.preimage continuous_subtype_val).isCompact
  obtain ⟨F,hFc,hFu,hF⟩ : ∃ F : Set C, IsClopen F ∧ (⟨u,huC⟩ : C) ∈ F ∧
      ∀ z ∈ F, (z : ℂ) ∉ N := by
    obtain ⟨T,hT⟩ := h2.elim_finite_subfamily_closed
      (fun s : {s : Set C // IsClopen s ∧ (⟨u,huC⟩ : C) ∈ s} => (s : Set C))
      (fun s => s.2.1.isClosed) h1.symm
    exact ⟨⋂ s ∈ T,(s : Set C),isClopen_biInter_finset fun s _ => s.2.1,
      mem_iInter₂.2 fun s _ => s.2.2,fun z hz hzN => disjoint_left.1 hT hzN hz⟩
  obtain ⟨O,hO,hOF⟩ := isOpen_induced_iff.1 hFc.2
  have hdis : Disjoint (Subtype.val '' F) N := by
    rw [disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ hzN
    exact hF z hz hzN
  refine ⟨Subtype.val '' F,⟨_,hFu,rfl⟩,(hFc.1.isCompact.image continuous_subtype_val).isClosed,?_,
    hdis,O ∩ ball 0 ρ,hO.inter isOpen_ball,?_⟩
  · rintro _ ⟨z,_,rfl⟩
    exact z.2.1
  · ext z; constructor
    · rintro ⟨w,hw,rfl⟩
      have h3 : w ∈ Subtype.val ⁻¹' O := hOF ▸ hw
      exact ⟨w.2.1,h3,mem_ball_zero_iff.2 (by
        by_contra! h4; exact disjoint_left.1 hdis ⟨w,hw,rfl⟩ (h.outsideDisk _ h4))⟩
    · rintro ⟨h3,h4,h5⟩
      refine ⟨⟨z,h3,ball_subset_closedBall h5⟩,?_,rfl⟩
      rw [← hOF]
      exact h4

/-- Genuine filled pullback confinement: an arbitrary connected set avoiding
    the raw portion of an actual target-preimage component cannot exit that
    component. Only component geometry enters; there is no degree assumption. -/
theorem pullback_stay {g : ℂ → ℂ} (hg : Continuous g) {a : ℂ}
    {T : Set ℂ} (hT : IsPreconnected T)
    (hTD : ∀ z ∈ T, z ∈ connectedComponentIn (g ⁻¹' target N y) a → g z ∉ D)
    {z : ℂ} (hz : z ∈ T) (hzW : z ∈ connectedComponentIn (g ⁻¹' target N y) a) :
    T ⊆ connectedComponentIn (g ⁻¹' target N y) a := by
  let W := connectedComponentIn (g ⁻¹' target N y) a
  have hpre : IsOpen (g ⁻¹' target N y) := h.target_open.preimage hg
  have hWo : IsOpen W := hpre.connectedComponentIn
  have hmap : MapsTo g W (target N y) := connectedComponentIn_subset _ _
  have hzU := hmap hzW
  obtain ⟨H,h1,h2,h3,h4,O',hO',hHO⟩ := h.closed_raw_piece (hTD z hz hzW)
    (fun hN => connectedComponentIn_subset _ _ hzU hN)
  obtain ⟨O,hO,hHs,hOc⟩ := normal_exists_closure_subset h2
    (h.rawOpen.isClosed_compl.inter hO'.isClosed_compl).isOpen_compl
    (fun w hw hw' => hw'.2 (hHO ▸ hw : w ∈ Dᶜ ∩ O').2)
  have hOH : ∀ w ∈ closure O, w ∉ D → w ∈ H := fun w hw hwD => by
    rw [hHO]; refine ⟨hwD,?_⟩
    by_contra h5
    exact hOc hw ⟨hwD,h5⟩
  have hsub : T ⊆ W ∩ g ⁻¹' O := by
    refine hT.subset_of_closure_inter_subset (hWo.inter (hO.preimage hg))
      ⟨z,hz,hzW,hHs h1⟩ ?_
    rintro w ⟨hw,hwT⟩
    have h5 : w ∈ closure W := closure_mono inter_subset_left hw
    have h6 : g w ∈ closure O := map_mem_closure hg hw fun x hx => hx.2
    by_cases hwW : w ∈ W
    · exact ⟨hwW,hHs (hOH _ h6 (hTD w hwT hwW))⟩
    · exfalso
      have hwcl : closure W ⊆ W ∪ (g ⁻¹' target N y)ᶜ := by
        simpa [W] using CutTopology.closure_comp hpre.isClosed_compl a
      have h7 : g w ∉ target N y := (hwcl h5).resolve_left hwW
      have h8 : g w ∈ N := (CutTopology.closure_comp h.outside_closed y (hmap.closure hg h5)).resolve_left h7
      exact disjoint_left.1 h4 (hOH _ h6 (h.outside_subset h8)) h8
  exact fun w hw => (hsub hw).1

/-- Compact inclusion of the entire filled preimage follows from inclusion of
    its raw part in a closed subset of the raw target. This is the core
    thickened-ray-domain implication used in the degree-d setting. -/
theorem pullback_closure_in {g : ℂ → ℂ} (hg : Continuous g) {a : ℂ}
    (hWb : Bornology.IsBounded (connectedComponentIn (g ⁻¹' target N y) a))
    {C' : Set ℂ} (hC : IsClosed C') (hCD : C' ⊆ D)
    (hsub : ∀ z ∈ connectedComponentIn (g ⁻¹' target N y) a, g z ∈ D → z ∈ C') :
    closure (connectedComponentIn (g ⁻¹' target N y) a) ⊆ target N y := by
  intro x hx
  by_contra hxU
  obtain ⟨S,s1,s2,s3,s4⟩ := h.outside_escape hxU
  have hSC : S ⊆ C'ᶜ := fun w hw hw' => s3 hw (h.raw_subset_target (hCD hw'))
  let V := connectedComponentIn C'ᶜ x
  have hVo : IsOpen V := hC.isOpen_compl.connectedComponentIn
  have hSV : S ⊆ V := s2.subset_connectedComponentIn s1 hSC
  obtain ⟨z,hzV,hzW⟩ := mem_closure_iff.1 hx V hVo (hSV s1)
  have h1 := h.pullback_stay hg (T:=V) isPreconnected_connectedComponentIn
    (fun w hw hwW hwD => (connectedComponentIn_subset _ _ hw : w ∈ C'ᶜ) (hsub w hwW hwD))
    hzV hzW
  exact s4 (hWb.subset (hSV.trans h1))

end RawFill
/-- Actual polynomial-like return from filled raw ray-region geometry.
    The capture condition only concerns the raw preimage (angular strips,
    landing disk and sector); the entire filled preimage is controlled by
    the theorem above. -/
theorem exists_return_from_filled_raw {d n : ℕ} (hd : 2 ≤ d) (c : ℂ)
    {D N : Set ℂ} {y : ℂ} {ρ : ℝ} (h : RawFill D N y ρ)
    {C' : Set ℂ} (hC : IsClosed C') (hCD : C' ⊆ D)
    (hCapture : ∀ z ∈ connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' target N y) 0,
      (criticalIter d c)^[n] z ∈ D → z ∈ C')
    (hSkip : ∀ z ∈ connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' target N y) 0,
      ∀ i, 0 < i → i < n → (criticalIter d c)^[i] z ≠ 0)
    (hOrbit : ∀ j : ℕ, (((criticalIter d c)^[n])^[j]) 0 ∈
      connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' target N y) 0) :
    ∃ L : LittleReturn d c n, (0:ℂ) ∈ littleFill L ∧
      L.V = target N y ∧ IsPreconnected L.Vᶜ ∧
      ∀ z ∈ L.U, ∀ i, 0 < i → i < n → (criticalIter d c)^[i] z ≠ 0 := by
  have hWb : Bornology.IsBounded (connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' target N y) 0) :=
    (ActualMarkedPreimageIsolation.iterate_preimage_bounded hd c n h.target_bounded).subset
      (connectedComponentIn_subset _ _)
  let L := ActualMarkedLittleReturn.returnOfComponent hd c h.target_open h.target_bounded
    (h.pullback_closure_in (return_continuous d c n) hWb hC hCD hCapture) hSkip
  exact ⟨L,hOrbit,rfl,h.target_full,hSkip⟩

end GeneralMultibrot.ActualFilledTargetPullback
