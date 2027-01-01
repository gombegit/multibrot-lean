/-
SPDX-License-Identifier: Apache-2.0
Exact plane/one-point-sphere correspondence for horizontal proper
homotopies with compact physical holes and Out={infty}, as in the
pinned Kurik AlignModel.sys. Endpoint tracks cannot jump to infinity.
-/
module
public import GeneralMultibrot.PrimitiveEmbeddedAlignedPath

@[expose] public section
open Set Filter Topology Metric Function
open GeneralMultibrot.PrimitiveHorizontalRetraction GeneralMultibrot.PrimitiveHomotopyLiftEnds
open GeneralMultibrot.PrimitiveAlignedPathCore

namespace GeneralMultibrot.PrimitiveSphereHorizontal
noncomputable section
set_option maxHeartbeats 5000000

abbrev Sph := OnePoint ℂ
def inc : C(ℂ,Sph) := ⟨(↑),OnePoint.continuous_coe⟩
def dn (x : Sph) : ℂ := x.elim 0 id
@[simp] theorem dn_coe (z : ℂ) : dn z=z := rfl
theorem coe_dn {x : Sph} (h : x≠OnePoint.infty) : ((dn x:ℂ):Sph)=x := by
  induction x using OnePoint.rec with
  | infty=>exact (h rfl).elim
  | coe z=>rfl
theorem dn_cont : ContinuousOn dn ({OnePoint.infty}:Set Sph)ᶜ := by
  intro x hx
  induction x using OnePoint.rec with
  | infty=>exact (hx rfl).elim
  | coe z=>
    refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt,OnePoint.nhds_coe_eq,tendsto_map'_iff]
    exact tendsto_id

def diskImage (D : Set ℂ) : Set Sph := inc '' D
def holes (D : Set ℂ) : Set Sph := diskImage D∪{OnePoint.infty}

theorem coe_mem_diskImage {D : Set ℂ} {z : ℂ} : (z:Sph)∈diskImage D↔z∈D := by
  constructor
  · rintro ⟨w,hw,he⟩
    exact (OnePoint.coe_injective he) ▸ hw
  · exact fun h=>mem_image_of_mem inc h

theorem coe_mem_holes {D : Set ℂ} {z : ℂ} : (z:Sph)∈holes D↔z∈D := by
  constructor
  · rintro (h|h)
    · exact coe_mem_diskImage.1 h
    · exact (OnePoint.coe_ne_infty z h).elim
  · exact fun h=>Or.inl (coe_mem_diskImage.2 h)

theorem diskImage_not_infty {D : Set ℂ} : OnePoint.infty∉diskImage D := by
  rintro ⟨z,hz,he⟩
  exact OnePoint.coe_ne_infty z he

def Proper (D : Set ℂ) (a : unitInterval→Sph) : Prop :=
  a 0∈holes D∧a 1∈holes D∧∀ t : unitInterval,t≠0→t≠1→a t∉holes D

def Hom (D : Set ℂ) (a b : C(unitInterval,Sph)) : Prop :=
  ∃ H : C(unitInterval×unitInterval,Sph),(∀ t,H (0,t)=a t)∧(∀ t,H (1,t)=b t)∧
    ∀ s,Proper D (fun t=>H (s,t))

def Trivial (D : Set ℂ) (a : C(unitInterval,Sph)) : Prop :=
  ∃ H : C(unitInterval×unitInterval,Sph),(∀ t,H (0,t)=a t)∧
    (∀ s,s≠1→Proper D (fun t=>H (s,t)))∧∀ t,H (1,t)∈holes D

theorem proper_coe_iff {D : Set ℂ} (b : unitInterval→ℂ) :
    Proper D (fun t=>(b t:Sph))↔HorizontalProper D b := by
  simp only [Proper,HorizontalProper,coe_mem_holes]

/-- A connected path entirely in the sphere hole set that meets a
physical disk can never reach the isolated outer puncture. -/
theorem connected_stays_disk {D : Set ℂ} (hD : IsCompact D)
    {S : Set Sph} (hS : IsPreconnected S) (hSub : S⊆holes D)
    (hMeet : (S∩diskImage D).Nonempty) : S⊆diskImage D := by
  intro z hz
  rcases hSub hz with h|h
  · exact h
  · obtain ⟨w,hw,hD',hI⟩ := isPreconnected_closed_iff.1 hS (diskImage D)
      ({OnePoint.infty}:Set Sph) (hD.image inc.continuous).isClosed isClosed_singleton
      hSub hMeet ⟨z,hz,h⟩
    have he : w=OnePoint.infty := hI
    exact (diskImage_not_infty (he ▸ hD')).elim

/-- Any sphere proper horizontal path with endpoints in physical disks
has a continuous genuine planar representative, uniquely by dn. -/
theorem proper_sphere_to_plane {D : Set ℂ} {a : C(unitInterval,Sph)} (ha : Proper D a)
    (ha0 : a 0∈diskImage D) (ha1 : a 1∈diskImage D) :
    ∃ b : C(unitInterval,ℂ),inc.comp b=a∧HorizontalProper D b := by
  have hf : ∀ t,a t≠OnePoint.infty := by
    intro t h
    by_cases ht : t=0
    · subst t;exact diskImage_not_infty (h ▸ ha0)
    by_cases ht' : t=1
    · subst t;exact diskImage_not_infty (h ▸ ha1)
    exact ha.2.2 t ht ht' (Or.inr h)
  let b : C(unitInterval,ℂ) := ⟨fun t=>dn (a t),dn_cont.comp_continuous a.continuous hf⟩
  have hEq : inc.comp b=a := ContinuousMap.ext fun t=>coe_dn (hf t)
  refine ⟨b,hEq,(proper_coe_iff b).1 ?_⟩
  exact (show (fun t=>(b t:Sph))=a from funext fun t=>coe_dn (hf t)).symm ▸ ha

theorem sphere_horizontal_hom_iff {D : Set ℂ} (hD : IsCompact D)
    (b b' : C(unitInterval,ℂ)) :
    Hom D (inc.comp b) (inc.comp b')↔HorizontalHomotopic D b b' := by
  constructor
  · rintro ⟨H,h0,h1,hP⟩
    have hTrack (t : unitInterval) (ht : t=0∨t=1) : ∀ s,H (s,t)∈diskImage D := by
      let a : C(unitInterval,Sph) := ⟨fun s=>H (s,t),H.continuous.comp (continuous_id.prodMk continuous_const)⟩
      have hs : range a⊆holes D := by
        rintro _ ⟨s,rfl⟩
        rcases ht with rfl|rfl
        · exact (hP s).1
        · exact (hP s).2.1
      have hs0 : a 0∈diskImage D := by
        have h := hs (mem_range_self 0)
        change H (0,t)∈holes D at h
        rw [h0] at h
        change (b t:Sph)∈holes D at h
        change H (0,t)∈diskImage D
        rw [h0]
        exact coe_mem_diskImage.2 (coe_mem_holes.1 h)
      exact fun s=>connected_stays_disk hD (isPreconnected_range a.continuous) hs
        ⟨a 0,mem_range_self 0,hs0⟩ (mem_range_self s)
    have hFinite (q : unitInterval×unitInterval) : H q≠OnePoint.infty := by
      rintro he
      by_cases h0' : q.2=0
      · exact diskImage_not_infty (he ▸ hTrack q.2 (Or.inl h0') q.1)
      by_cases h1' : q.2=1
      · exact diskImage_not_infty (he ▸ hTrack q.2 (Or.inr h1') q.1)
      exact (hP q.1).2.2 q.2 h0' h1' (Or.inr he)
    let G : C(unitInterval×unitInterval,ℂ) := ⟨fun q=>dn (H q),dn_cont.comp_continuous H.continuous hFinite⟩
    have hG (s t : unitInterval) : (G (s,t):Sph)=H (s,t) := coe_dn (hFinite (s,t))
    refine ⟨G,fun t=>OnePoint.coe_injective ((hG 0 t).trans (h0 t)),
      fun t=>OnePoint.coe_injective ((hG 1 t).trans (h1 t)),?_⟩
    intro s;apply (proper_coe_iff (fun t=>G (s,t))).1
    have he : (fun t=>(G (s,t):Sph))=(fun t=>H (s,t)) := funext (hG s)
    rw [he];exact hP s
  · rintro ⟨H,h0,h1,hP⟩
    exact ⟨inc.comp H,fun t=>congrArg inc (h0 t),fun t=>congrArg inc (h1 t),
      fun s=>(proper_coe_iff (fun t=>H (s,t))).2 (hP s)⟩

theorem sphere_horizontal_trivial_iff {D : Set ℂ} (hD : IsCompact D) (b : C(unitInterval,ℂ)) :
    Trivial D (inc.comp b)↔HorizontalTrivial D b := by
  constructor
  · rintro ⟨H,h0,hP,h1⟩
    have hTrack (t : unitInterval) (ht : t=0∨t=1) : ∀ s,H (s,t)∈diskImage D := by
      let a : C(unitInterval,Sph) := ⟨fun s=>H (s,t),H.continuous.comp (continuous_id.prodMk continuous_const)⟩
      have hs : range a⊆holes D := by
        rintro _ ⟨s,rfl⟩
        by_cases hs : s=1
        · subst s;exact h1 t
        · rcases ht with rfl|rfl
          · exact (hP s hs).1
          · exact (hP s hs).2.1
      have hs0 : a 0∈diskImage D := by
        have h := hs (mem_range_self 0)
        change H (0,t)∈holes D at h
        rw [h0] at h
        change (b t:Sph)∈holes D at h
        change H (0,t)∈diskImage D
        rw [h0]
        exact coe_mem_diskImage.2 (coe_mem_holes.1 h)
      exact fun s=>connected_stays_disk hD (isPreconnected_range a.continuous) hs
        ⟨a 0,mem_range_self 0,hs0⟩ (mem_range_self s)
    have hLast (t : unitInterval) : H (1,t)∈diskImage D := by
      let a : C(unitInterval,Sph) := ⟨fun t=>H (1,t),H.continuous.comp (continuous_const.prodMk continuous_id)⟩
      exact connected_stays_disk hD (isPreconnected_range a.continuous) (range_subset_iff.2 h1)
        ⟨a 0,mem_range_self 0,hTrack 0 (Or.inl rfl) 1⟩ (mem_range_self t)
    have hFinite (q : unitInterval×unitInterval) : H q≠OnePoint.infty := by
      rintro he
      by_cases hs : q.1=1
      · have h := hLast q.2
        rw [←hs] at h
        exact diskImage_not_infty (he ▸ h)
      by_cases h0' : q.2=0
      · exact diskImage_not_infty (he ▸ hTrack q.2 (Or.inl h0') q.1)
      by_cases h1' : q.2=1
      · exact diskImage_not_infty (he ▸ hTrack q.2 (Or.inr h1') q.1)
      exact (hP q.1 hs).2.2 q.2 h0' h1' (Or.inr he)
    let G : C(unitInterval×unitInterval,ℂ) := ⟨fun q=>dn (H q),dn_cont.comp_continuous H.continuous hFinite⟩
    have hG (s t : unitInterval) : (G (s,t):Sph)=H (s,t) := coe_dn (hFinite (s,t))
    refine ⟨G,fun t=>OnePoint.coe_injective ((hG 0 t).trans (h0 t)),?_,?_⟩
    · intro s hs;apply (proper_coe_iff (fun t=>G (s,t))).1
      have he : (fun t=>(G (s,t):Sph))=(fun t=>H (s,t)) := funext (hG s)
      rw [he];exact hP s hs
    · intro t;apply coe_mem_diskImage.1;rw [hG];exact hLast t
  · rintro ⟨H,h0,hP,h1⟩
    exact ⟨inc.comp H,fun t=>congrArg inc (h0 t),fun s hs=>(proper_coe_iff (fun t=>H (s,t))).2 (hP s hs),
      fun t=>coe_mem_holes.2 (h1 t)⟩

end
end GeneralMultibrot.PrimitiveSphereHorizontal
