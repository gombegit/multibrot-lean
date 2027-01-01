/-
Actual degree-d critical sheet and raw-sector connectedness.
These lemmas discharge the covering degree/connected-raw-preimage
part of the pinned PullA model without using a quadratic chart.
-/
module
public import GeneralMultibrot.ActualLittleConnected

@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.ActualPreimageFullness
open GeneralMultibrot.ActualLittleConnected
open GeneralMultibrot.FatouComponentCover
open GeneralMultibrot.PolynomialCovering
open Classical

namespace GeneralMultibrot.ActualReturnDegree
set_option maxHeartbeats 1500000

/-- For an actual continuous open map on a proper relative source,
    the preimage in that source of a connected open target subset
    containing the one-preimage marked value is preconnected. -/
theorem proper_preimage_connected_of_one_fiber {F : ℂ→ℂ}
    (hF : Continuous F) (hFo : IsOpenMap F)
    {U V : Set ℂ} (hU : IsOpen U)
    (hproper : ∀ C : Set ℂ, IsCompact C → C ⊆ V → IsCompact (U ∩ F ⁻¹' C))
    {a : ℂ} (haU : a∈U) (hUnique : ∀ z∈U, F z=F a → z=a)
    {D : Set ℂ} (hD : IsOpen D) (hDc : IsPreconnected D) (hDV : D⊆V) (haD : F a∈D) :
    IsPreconnected (U ∩ F ⁻¹' D) := by
  have hDP : IsPathConnected D := hD.isConnected_iff_isPathConnected.mp ⟨⟨F a,haD⟩,hDc⟩
  refine isPreconnected_of_forall a ?_
  rintro z ⟨hzU,hzD⟩
  let J := hDP.joinedIn (F a) haD (F z) hzD
  let C := range J.somePath
  have hCD : C⊆D := fun w ⟨s,hs⟩ => hs ▸ J.somePath_mem s
  have hCc : IsCompact C := isCompact_range J.somePath.continuous
  have hCp : IsPreconnected C := isPreconnected_range J.somePath.continuous
  have haC : F a∈C := ⟨0,J.somePath.source⟩
  have hzC : F z∈C := ⟨1,J.somePath.target⟩
  have hP := hproper C hCc (hCD.trans hDV)
  exact ⟨U ∩ F ⁻¹' C,inter_subset_inter_right _ (preimage_mono hCD),⟨haU,haC⟩,
    ⟨hzU,hzC⟩,compact_preimage_connected_of_one_fiber hF hFo hU hCp hP haU haC hUnique⟩

/-- The entire preimage under z^d+c of an actual bounded connected open
    set containing c is connected. The actual compact inverse images
    used in the proof have exactly one point over c. -/
theorem critical_preimage_connected {d : ℕ} (hd : 2≤d) (c : ℂ)
    {V : Set ℂ} (hVo : IsOpen V) (hVc : IsPreconnected V) (hc : c∈V) :
    IsPreconnected ((criticalIter d c) ⁻¹' V) := by
  have h0 : criticalIter d c 0=c := criticalIter_zero (by omega : 0<d) c
  have hF : Continuous (criticalIter d c) := by unfold criticalIter; fun_prop
  have hUnique : ∀ z ∈ (univ : Set ℂ), criticalIter d c z=criticalIter d c 0 → z=0 := by
    intro z _ hz
    rw [h0] at hz
    change z^d+c=c at hz
    have hz' : z^d=0 := by linear_combination hz
    by_contra hne
    exact pow_ne_zero d hne hz'
  have hproper : ∀ C : Set ℂ, IsCompact C → C⊆V →
      IsCompact ((univ : Set ℂ) ∩ (criticalIter d c) ⁻¹' C) := by
    intro C hC _
    rw [univ_inter]
    have hbd : Bornology.IsBounded ((criticalIter d c) ⁻¹' C) := by
      simpa using iterate_preimage_bounded hd c 1 hC.isBounded
    exact isCompact_of_isClosed_isBounded (hC.isClosed.preimage hF) hbd
  simpa only [univ_inter] using proper_preimage_connected_of_one_fiber hF (criticalIter_isOpenMap hd c)
    isOpen_univ hproper (a:=0) trivial hUnique hVo hVc subset_rfl (h0.symm ▸ hc)

/-- A genuine component over a bounded full open target avoiding the
    critical value is carried biholomorphically (bijectively and unramified)
    onto the target. -/
theorem noncritical_component_bijective {d : ℕ} (hd : 2≤d) (c : ℂ)
    {V : Set ℂ} (hVo : IsOpen V) (hVc : IsPreconnected V)
    (hVb : Bornology.IsBounded V) (hVf : IsPreconnected Vᶜ) (hc : c∉V)
    {a : ℂ} (ha : criticalIter d c a∈V) :
    BijOn (criticalIter d c) (connectedComponentIn ((criticalIter d c) ⁻¹' V) a) V := by
  let U := connectedComponentIn ((criticalIter d c) ⁻¹' V) a
  have hUo : IsOpen U := (hVo.preimage (by unfold criticalIter; fun_prop)).connectedComponentIn
  have hmap : MapsTo (criticalIter d c) U V := connectedComponentIn_subset _ _
  have he := phase_image_component (n:=1) (i:=1) hd c le_rfl hVo hVb (a:=a) (by simpa using ha)
  have hcomp : connectedComponentIn V (criticalIter d c a) = V :=
    subset_antisymm (connectedComponentIn_subset _ _) (hVc.subset_connectedComponentIn ha subset_rfl)
  have him : criticalIter d c '' U=V := by
    simpa only [U,iterate_one,Nat.sub_self,iterate_zero,id_eq,preimage_id,hcomp] using he
  refine ⟨hmap,noncritical_full_sheet_inj hd c hUo isPreconnected_connectedComponentIn hVb hVf hc hmap,?_⟩
  change SurjOn (criticalIter d c) U V
  rw [← him]
  exact surjOn_image _ _

/-- On the actual full-target critical return, every connected open
    raw target subpiece containing the critical value has a connected
    actual raw inverse portion. The proof uses true properness. -/
theorem actual_raw_preimage_connected {d n : ℕ} (hd : 2≤d) {c : ℂ} (hn : 0 < n)
    (L : LittleReturn d c n)
    (hUeq : L.U=connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' L.V) 0)
    (hVb : Bornology.IsBounded L.V) (hVf : IsPreconnected L.Vᶜ)
    (hSkip : ∀ z∈L.U, ∀ i, 0 < i → i < n → (criticalIter d c)^[i] z≠0)
    (h0 : (0:ℂ)∈L.U) {D : Set ℂ} (hD : IsOpen D)
    (hDc : IsPreconnected D) (hDV : D⊆L.V) (h0D : (criticalIter d c)^[n] 0∈D) :
    IsPreconnected (L.U ∩ ((criticalIter d c)^[n]) ⁻¹' D) := by
  have hUnique : ∀ z∈L.U, (criticalIter d c)^[n] z=(criticalIter d c)^[n] 0 → z=0 := by
    rw [hUeq]
    exact critical_return_fiber_unique hd c hn L.Vopen hVb hVf (L.maps h0) (hUeq ▸ hSkip)
  exact proper_preimage_connected_of_one_fiber (return_continuous d c n) (iterate_isOpenMap hd c n)
    L.Uopen (fun _ hC hCV => return_preimage_compact L hC hCV) h0 hUnique hD hDc hDV h0D


/-- Exact actual degree d of the unicritical polynomial-like return.
    The earlier phases are proved to be noncritical full sheets; the
    first sheet contains all d roots, not just two selected branches. -/
theorem critical_return_fiber_natCard {d n : ℕ} (hd : 2≤d) (c : ℂ) (hn : 0<n)
    {V : Set ℂ} (hVo : IsOpen V) (hVc : IsPreconnected V)
    (hVb : Bornology.IsBounded V) (hVf : IsPreconnected Vᶜ)
    (h0 : (criticalIter d c)^[n] 0∈V)
    (hSkip : ∀ z ∈ connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) 0,
      ∀ i, 0 < i → i < n → (criticalIter d c)^[i] z≠0)
    {w : ℂ} (hw : w∈V) (hw0 : w≠(criticalIter d c)^[n] 0) :
    Nat.card {z : ℂ // z ∈ connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) 0 ∧
      (criticalIter d c)^[n] z=w} = d := by
  let f := criticalIter d c
  let U := connectedComponentIn (f^[n] ⁻¹' V) 0
  let W : ℕ→Set ℂ := fun i => (f^[i]) '' U
  have h0U : (0:ℂ)∈U := mem_connectedComponentIn h0
  have hWopen (i : ℕ) : IsOpen (W i) := iterate_isOpenMap hd c i _
    (hVo.preimage (return_continuous d c n)).connectedComponentIn
  have hWcon (i : ℕ) : IsPreconnected (W i) :=
    (isPreconnected_connectedComponentIn : IsPreconnected U).image _ (return_continuous d c i).continuousOn
  have hWphase (i : ℕ) (hi : i≤n) :
      W i = connectedComponentIn (f^[n-i] ⁻¹' V) (f^[i] 0) :=
    phase_image_component hd c hi hVo hVb h0
  have hWb (i : ℕ) (hi : i≤n) : Bornology.IsBounded (W i) := by
    rw [hWphase i hi]
    exact (iterate_preimage_bounded hd c (n-i) hVb).subset (connectedComponentIn_subset _ _)
  have hWfull (i : ℕ) (hi : i≤n) : IsPreconnected (W i)ᶜ := by
    rw [hWphase i hi]; exact actual_return_source_full hd hVo hVb hVf
  have hStep (i : ℕ) : f '' W i = W (i+1) := by
    change f '' (f^[i] '' U) = f^[i+1] '' U
    rw [image_image]
    congr 1
    funext z
    exact (iterate_succ_apply' f i z).symm
  have hInj (i : ℕ) (hi : 0 < i) (hin : i < n) : InjOn f (W i) := by
    have hcrit : (0:ℂ)∉W i := by
      rintro ⟨z,hz,he⟩
      exact hSkip z hz i hi hin he
    have hcNext : c∉W (i+1) := by
      rw [← hStep i]
      rintro ⟨z,hz,hzF⟩
      change z^d+c=c at hzF
      have hzD : z^d=0 := by linear_combination hzF
      have hz0 : z=0 := by by_contra hh; exact pow_ne_zero d hh hzD
      exact hcrit (hz0 ▸ hz)
    exact noncritical_full_sheet_inj hd c (hWopen i) (hWcon i)
      (hWb (i+1) (by omega)) (hWfull (i+1) (by omega)) hcNext
      (fun z hz => by rw [← hStep i]; exact mem_image_of_mem f hz)
  have hWn : W n=V := by
    rw [hWphase n le_rfl,Nat.sub_self,iterate_zero,preimage_id]
    exact subset_antisymm (connectedComponentIn_subset _ _) (hVc.subset_connectedComponentIn h0 subset_rfl)
  have hW1 : W 1=f '' U := by simp [W]
  have hc1 : c∈W 1 := by
    rw [hW1,← criticalIter_zero (by omega : 0<d) c]
    exact mem_image_of_mem f h0U
  have hImage (k : ℕ) : f^[k] '' W 1 = W (k+1) := by
    rw [hW1,image_image]
    change (fun z => f^[k] (f z)) '' U = f^[k+1] '' U
    congr 1
  have hTailInj : ∀ k≤n-1, InjOn (f^[k]) (W 1) := by
    intro k
    induction k with
    | zero => intro _; simpa using injOn_id
    | succ k ih =>
      intro hk a ha b hb he
      have ha' : f^[k] a ∈ W (k+1) := by rw [← hImage]; exact mem_image_of_mem _ ha
      have hb' : f^[k] b ∈ W (k+1) := by rw [← hImage]; exact mem_image_of_mem _ hb
      have he' : f (f^[k] a)=f (f^[k] b) := by
        simpa only [iterate_succ_apply'] using he
      exact ih (by omega) ha hb (hInj (k+1) (by omega) (by omega) ha' hb' he')
  have hTailOnto : f^[n-1] '' W 1=V := by
    rw [hImage,show n-1+1=n by omega,hWn]
  have hUeq : U=f ⁻¹' W 1 := by
    refine subset_antisymm (fun z hz => by rw [hW1]; exact mem_image_of_mem _ hz) ?_
    have hcon := critical_preimage_connected hd c (hWopen 1) (hWcon 1) hc1
    have hsub : f ⁻¹' W 1 ⊆ f^[n] ⁻¹' V := by
      intro z hz
      have he : f^[n-1] (f z)∈V := by rw [← hTailOnto]; exact mem_image_of_mem _ hz
      rw [← iterate_succ_apply,show (n-1).succ=n by omega] at he
      exact he
    have h0W : (0:ℂ)∈f ⁻¹' W 1 := by
      rw [hW1]; exact mem_image_of_mem f h0U
    exact hcon.subset_connectedComponentIn h0W hsub
  obtain ⟨v,hv,hvw⟩ : w∈f^[n-1] '' W 1 := hTailOnto.symm ▸ hw
  have hv0 : v≠c := by
    intro hv'
    rw [hv',← criticalIter_zero (by omega : 0<d) c] at hvw
    change f^[n-1] (f 0)=w at hvw
    rw [← iterate_succ_apply,show (n-1).succ=n by omega] at hvw
    exact hw0 hvw.symm
  have hEq (z : ℂ) : (z∈U ∧ f^[n] z=w) ↔ f z=v := by
    constructor
    · rintro ⟨hz,hzw⟩
      have hzW : f z∈W 1 := by rw [hW1]; exact mem_image_of_mem _ hz
      apply hTailInj (n-1) le_rfl hzW hv
      rw [← iterate_succ_apply,show (n-1).succ=n by omega,hzw,hvw]
    · intro hz
      have hzU : z∈U := by rw [hUeq]; change f z∈W 1; rw [hz]; exact hv
      refine ⟨hzU,?_⟩
      rw [← show (n-1).succ=n by omega,iterate_succ_apply,hz,hvw]
  let e : {z : ℂ // z∈U ∧ f^[n] z=w} ≃ {z : ℂ // f z=v} :=
    Equiv.subtypeEquivRight hEq
  exact (Nat.card_congr e).trans (criticalIter_fiber_natCard d (by omega) c v hv0)

end GeneralMultibrot.ActualReturnDegree
