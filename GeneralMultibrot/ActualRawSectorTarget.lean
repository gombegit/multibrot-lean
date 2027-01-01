/-
The actual raw sector-plus-angular-strips-plus-landing-disk target
and its full filled target. This realizes the pinned PullB raw target
construction without assuming Jordan regularity or global ray landing.
-/
module
public import GeneralMultibrot.ActualDynamicalRaySectors
public import GeneralMultibrot.ActualFilledTargetPullback
public import GeneralMultibrot.ExteriorCovering
@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualDynamicalSectorSeparation
open GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualShiftedRayModel
open GeneralMultibrot.ActualTubeSheetSelection
open GeneralMultibrot.ActualFilledTargetPullback
open GeneralMultibrot.ExteriorCovering
namespace GeneralMultibrot.ActualRawSectorTarget
set_option maxHeartbeats 1500000

noncomputable def sectorBelow {d : ℕ} (hd : 2≤d) (c : ℂ) (A B cap : ℝ) (q : ℂ) : Set ℂ :=
  connectedComponentIn (actualClosedRay hd c A q ∪ actualClosedRay hd c B q)ᶜ
    (physicalStrip hd c (1,(A+B)/2)) ∩ {z : ℂ | greenPotential d c z<cap}

noncomputable def rawRegion {d : ℕ} (hd : 2≤d) (c : ℂ)
    (A B cap s ε ρ : ℝ) (q : ℂ) : Set ℂ :=
  ((sectorBelow hd c A B cap q ∪ openTube hd c A s cap ε) ∪
    openTube hd c B s cap ε) ∪ ball q ρ

theorem actual_raw_region_properties {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {A B cap s ε ρ : ℝ} {q : ℂ} (hAB : A<B) (hB1 : B<A+1)
    (hs : 0<s) (hsc : s<cap) (hε : 0<ε) (hρ : 0<ρ)
    (hlandA : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q)) :
    IsOpen (rawRegion hd c A B cap s ε ρ q) ∧
    IsPreconnected (rawRegion hd c A B cap s ε ρ q) ∧
    Bornology.IsBounded (rawRegion hd c A B cap s ε ρ q) ∧
    q∈rawRegion hd c A B cap s ε ρ q := by
  let G := actualClosedRay hd c A q ∪ actualClosedRay hd c B q
  let U := connectedComponentIn Gᶜ (physicalStrip hd c (1,(A+B)/2))
  let S := sectorBelow hd c A B cap q
  let TA := openTube hd c A s cap ε
  let TB := openTube hd c B s cap ε
  have hcap : 0<cap := hs.trans hsc
  obtain ⟨hUo,_,_,_,hEU,_⟩ := dynamical_ray_pair_two_components hd hc hAB hB1 hlandA hlandB
  have hgc : Continuous (fun z : ℂ=>greenPotential d c z) :=
    (continuous_greenPotential d hd).comp (continuous_const.prodMk continuous_id)
  have hSo : IsOpen S := hUo.inter (isOpen_lt hgc continuous_const)
  have hScon : IsPreconnected S := actual_truncated_left_sector_preconnected hd hc hAB hB1 hcap hlandA hlandB
  have hTubeOpen (a : ℝ) : IsOpen (openTube hd c a s cap ε) :=
    physicalStrip_open_image hd hc (isOpen_Ioo.prod isOpen_Ioo) (fun _ hq => hs.trans hq.1.1)
  have hTubeCon (a : ℝ) : IsPreconnected (openTube hd c a s cap ε) :=
    openTube_preconnected hd hc hs
  have hSpoint {t θ : ℝ} (ht : 0<t) (htcap : t<cap) (hθ : θ∈Ioo A B) :
      physicalStrip hd c (t,θ)∈S := by
    exact ⟨hEU ⟨(t,θ),⟨ht,hθ⟩,rfl⟩,by
      change greenPotential d c (physicalStrip hd c (t,θ))<cap
      rw [physicalStrip_green hd hc ht]; exact htcap⟩
  let k := min ε (B-A)/2
  have hk : 0<k := half_pos (lt_min hε (sub_pos.mpr hAB))
  have hkε : k<ε := (half_lt_self (lt_min hε (sub_pos.mpr hAB))).trans_le (min_le_left _ _)
  have hkAB : k<B-A := (half_lt_self (lt_min hε (sub_pos.mpr hAB))).trans_le (min_le_right _ _)
  let t := (s+cap)/2
  have hts : s<t := by dsimp [t]; linarith
  have htc : t<cap := by dsimp [t]; linarith
  have htpos : 0<t := hs.trans hts
  have hxA : physicalStrip hd c (t,A+k)∈S :=
    hSpoint htpos htc ⟨by linarith,by linarith⟩
  have hxAT : physicalStrip hd c (t,A+k)∈TA :=
    ⟨(t,A+k),⟨⟨hts,htc⟩,⟨by linarith,by linarith⟩⟩,rfl⟩
  have hxB : physicalStrip hd c (t,B-k)∈S :=
    hSpoint htpos htc ⟨by linarith,by linarith⟩
  have hxBT : physicalStrip hd c (t,B-k)∈TB :=
    ⟨(t,B-k),⟨⟨hts,htc⟩,⟨by linarith,by linarith⟩⟩,rfl⟩
  have hST : IsPreconnected ((S∪TA)∪TB) :=
    (hScon.union _ hxA hxAT (hTubeCon A)).union _ (Or.inl hxB) hxBT (hTubeCon B)
  have hnear : ∀ᶠ v : ℝ in 𝓝[>] 0, physicalStrip hd c (v,A)∈ball q ρ :=
    hlandA.eventually (ball_mem_nhds q hρ)
  have hsmall : ∀ᶠ v : ℝ in 𝓝[>] 0,v∈Ioo (0:ℝ) cap := Ioo_mem_nhdsGT hcap
  obtain ⟨v,hv,hvB⟩ := (hsmall.and hnear).exists
  obtain ⟨η,hη,hηsub⟩ := exists_low_tube_capture hd hc (a:=A) (t:=v) hv.1
    (fun g hg => by have he : g=v := le_antisymm hg.2 hg.1; rwa [he])
  let k' := min η (B-A)/2
  have hk' : 0<k' := half_pos (lt_min hη (sub_pos.mpr hAB))
  have hk'η : k'<η := (half_lt_self (lt_min hη (sub_pos.mpr hAB))).trans_le (min_le_left _ _)
  have hk'AB : k'<B-A := (half_lt_self (lt_min hη (sub_pos.mpr hAB))).trans_le (min_le_right _ _)
  have hxS : physicalStrip hd c (v,A+k')∈S :=
    hSpoint hv.1 hv.2 ⟨by linarith,by linarith⟩
  have hxBall : physicalStrip hd c (v,A+k')∈ball q ρ :=
    hηsub ⟨(v,A+k'),⟨⟨le_rfl,le_rfl⟩,⟨by linarith,by linarith⟩⟩,rfl⟩
  have hSb : Bornology.IsBounded S := (isCompact_greenSet hd c (I:=Icc 0 cap) isCompact_Icc).isBounded.subset
    (fun z hz => ⟨greenPotential_nonneg d hd c z,hz.2.le⟩)
  have hTb (a : ℝ) : Bornology.IsBounded (openTube hd c a s cap ε) :=
    (closedTube_compact hd hc hs).isBounded.subset (openTube_subset_closedTube hd c _ _ _ _)
  change IsOpen (((S∪TA)∪TB)∪ball q ρ) ∧ IsPreconnected (((S∪TA)∪TB)∪ball q ρ) ∧
    Bornology.IsBounded (((S∪TA)∪TB)∪ball q ρ) ∧ q∈(((S∪TA)∪TB)∪ball q ρ)
  exact ⟨((hSo.union (hTubeOpen A)).union (hTubeOpen B)).union isOpen_ball,
    hST.union _ (Or.inl (Or.inl hxS)) hxBall (convex_ball q ρ).isPreconnected,
    ((hSb.union (hTb A)).union (hTb B)).union isBounded_ball,Or.inr (mem_ball_self hρ)⟩

/-- Existence of the actual full raw target is proved for every pair of
    genuine landing rays and every specified positive strip/disk width.
    Selection and capture of its critical return source remain separate
    actual marked incidence conditions. -/
theorem exists_actual_raw_filled_target {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {A B cap s ε ρ : ℝ} {q : ℂ} (hAB : A<B) (hB1 : B<A+1)
    (hs : 0<s) (hsc : s<cap) (hε : 0<ε) (hρ : 0<ρ)
    (hlandA : Tendsto (fun u=>physicalStrip hd c (u,A)) (𝓝[>] 0) (𝓝 q))
    (hlandB : Tendsto (fun u=>physicalStrip hd c (u,B)) (𝓝[>] 0) (𝓝 q)) :
    ∃ N : Set ℂ, ∃ R : ℝ, RawFill (rawRegion hd c A B cap s ε ρ q) N q R := by
  obtain ⟨hDo,hDc,hDb,hqD⟩ := actual_raw_region_properties hd hc hAB hB1 hs hsc hε hρ hlandA hlandB
  exact exists_rawFill hDo hDc hDb hqD

end GeneralMultibrot.ActualRawSectorTarget
