/-
Private GeneralMultibrot research development.
Actual old-star cells under a positive equipotential cutoff.
Every assertion is about physical external rays of z^d+c.
-/
module
public import GeneralMultibrot.ActualOldStarMarks
public import GeneralMultibrot.ActualCharacteristicSector
public import GeneralMultibrot.ActualSectorSimplyConnected

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.DynamicalBoettcherGlobal
open GeneralMultibrot.ActualMarkedRayCuts GeneralMultibrot.ActualMarkedRaySheet
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualCharacteristicSectorCore
open GeneralMultibrot.ActualRayStripPullback GeneralMultibrot.ActualSectorSimplyConnected
open GeneralMultibrot.ExteriorCovering
namespace GeneralMultibrot.ActualOldStarCells
set_option maxHeartbeats 2000000

theorem closed_ray_preconnected {d : ℕ} (hd : 2≤d) {c x u : ℂ}
    (hc : c∈multibrotSet d) (hu : u∈phases d hd c x) :
    IsPreconnected (closedRay (chi d hd) c u x) := by
  let r := rayPt (chi d hd) c u
  have hcont : Continuous (extendLanding r x) :=
    continuous_extendLanding (continuousOn_ray hd (globalChart d hd) hc hu.1) hu.2
  have he : closedRay (chi d hd) c u x = extendLanding r x '' Ici (0:ℝ) := by
    ext z;constructor
    · rintro (hz|⟨t,ht,rfl⟩)
      · exact ⟨0,le_rfl,by simpa [extendLanding] using hz.symm⟩
      · exact ⟨t,ht.le,by simp [extendLanding,show 0<t from ht,r]⟩
    · rintro ⟨t,ht,rfl⟩
      rcases ht.eq_or_lt with h|h
      · subst t;exact Or.inl (by simp [extendLanding])
      · exact Or.inr ⟨t,h,by simp [extendLanding,h,r]⟩
  rw [he]
  exact isPreconnected_Ici.image _ hcont.continuousOn

theorem star_preconnected {d : ℕ} (hd : 2≤d) {c x : ℂ}
    (hc : c∈multibrotSet d) : IsPreconnected (star d hd c x) := by
  refine isPreconnected_of_forall x ?_
  intro z hz
  obtain ⟨u,hu,hr⟩ := mem_iUnion₂.1 hz
  exact ⟨closedRay (chi d hd) c u x,fun w hw=>mem_iUnion₂.2 ⟨u,hu,hw⟩,
    Or.inl rfl,hr,closed_ray_preconnected hd hc hu⟩

/-- The closed outer physical annulus from height H to infinity. -/
def outer (d : ℕ) (c : ℂ) (H : ℝ) : Set ℂ :=
  {z | H≤greenPotential d c z}

def truncatedCuts (d : ℕ) (hd : 2≤d) (c : ℂ) (X : Set ℂ) (H : ℝ) : Set ℂ :=
  oldCuts d hd c X ∪ outer d c H

def cell (d : ℕ) (hd : 2≤d) (c : ℂ) (X : Set ℂ) (H : ℝ) (a : ℂ) : Set ℂ :=
  connectedComponentIn (truncatedCuts d hd c X H)ᶜ a

theorem outer_preconnected {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {H : ℝ} (hH : 0<H) :
    IsPreconnected (outer d c H) := by
  have he : outer d c H=physicalStrip hd c '' (Ici H ×ˢ (univ:Set ℝ)) := by
    ext z;constructor
    · intro hz
      obtain ⟨p,hp,_,hpz⟩ := physicalStrip_onto hd hc (hH.trans_le hz)
      have hg : greenPotential d c z=p.1 := by rw [←hpz,physicalStrip_green hd hc hp]
      exact ⟨p,⟨hg ▸ hz,mem_univ _⟩,hpz⟩
    · rintro ⟨p,hp,rfl⟩
      change H≤greenPotential d c (physicalStrip hd c p)
      rw [physicalStrip_green hd hc (hH.trans_le hp.1)]
      exact hp.1
  rw [he]
  exact (isPreconnected_Ici.prod isPreconnected_univ).image _
    ((continuousOn_physicalStrip hd hc).mono fun p hp=>hH.trans_le hp.1)

theorem outer_isClosed {d : ℕ} (hd : 2≤d) (c : ℂ) (H : ℝ) :
    IsClosed (outer d c H) :=
  isClosed_le continuous_const ((continuous_greenPotential d hd).comp
    (continuous_const.prodMk continuous_id))

theorem truncatedCuts_closed_connected {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {X : Set ℂ} (hX : X.Finite)
    (hRep : ∀ x∈X,∃ p,ExactPeriodicPoint d c x p ∧ 1<‖cycleMultiplier d c x p‖)
    {H : ℝ} (hH : 0<H) :
    IsClosed (truncatedCuts d hd c X H) ∧ IsConnected (truncatedCuts d hd c X H) := by
  let O := outer d c H
  have hO := outer_preconnected hd hc hH
  let a := physicalStrip hd c (H,0)
  have ha : a∈O := by change H≤greenPotential d c a;rw [physicalStrip_green hd hc hH]
  refine ⟨(oldCuts_isClosed hd hc hX hRep).union (outer_isClosed hd c H),⟨⟨a,Or.inr ha⟩,?_⟩⟩
  refine isPreconnected_of_forall a ?_
  intro z hz
  rcases hz with hz|hz
  · obtain ⟨x,hx,hzS⟩ := mem_iUnion₂.1 hz
    obtain ⟨u,hu,hzu⟩ := mem_iUnion₂.1 hzS
    let b := rayPt (chi d hd) c u H
    have hbS : b∈star d hd c x := mem_iUnion₂.2 ⟨u,hu,Or.inr ⟨H,hH,rfl⟩⟩
    have hbO : b∈O := by change H≤greenPotential d c b;rw [ray_green hd (globalChart d hd) hc hu.1 hH]
    exact ⟨star d hd c x∪O,union_subset
      (fun w hw=>Or.inl (mem_iUnion₂.2 ⟨x,hx,hw⟩)) subset_union_right,
      Or.inr ha,Or.inl hzS,(star_preconnected hd hc).union b hbS hbO hO⟩
  · exact ⟨O,subset_union_right,ha,hz,hO⟩

/-- Every actual finite old-star cell cut off at positive height is a
bounded full connected domain. In particular true inverse sheets of a
noncritical cell are unramified; no schematic combinatorial assertion
is used to establish fullness. -/
theorem cell_properties {d : ℕ} (hd : 2≤d) {c : ℂ}
    (hc : c∈multibrotSet d) {X : Set ℂ} (hX : X.Finite)
    (hRep : ∀ x∈X,∃ p,ExactPeriodicPoint d c x p ∧ 1<‖cycleMultiplier d c x p‖)
    {H : ℝ} (hH : 0<H) {a : ℂ} (ha : a∉truncatedCuts d hd c X H) :
    IsOpen (cell d hd c X H a) ∧ IsConnected (cell d hd c X H a) ∧
    IsBounded (cell d hd c X H a) ∧ IsPreconnected ((cell d hd c X H a)ᶜ) := by
  obtain ⟨hG,hGc⟩ := truncatedCuts_closed_connected hd hc hX hRep hH
  have hsub : cell d hd c X H a⊆{z | greenPotential d c z∈Icc 0 H} := by
    intro z hz
    have h := connectedComponentIn_subset _ _ hz
    exact ⟨greenPotential_nonneg d hd c z,le_of_lt (lt_of_not_ge (fun he=>h (Or.inr he)))⟩
  exact ⟨hG.isOpen_compl.connectedComponentIn,⟨⟨a,mem_connectedComponentIn ha⟩,
    isPreconnected_connectedComponentIn⟩,(isCompact_greenSet hd c (I:=Icc 0 H) isCompact_Icc).isBounded.subset hsub,
    CutTopology.compl_comp_preconn hG hGc a⟩

end GeneralMultibrot.ActualOldStarCells
