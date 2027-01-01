/-
Actual angular strip sheet selection. Each pulled-back open strip
belongs in its entirety to the actual preimage component selected by
a single reference ray point. The closed strips have a finite deck
representative family suitable for compact raw-capture certificates.
-/
module
public import GeneralMultibrot.ActualRayStripPullback
@[expose] public section
open Set Filter Topology Metric Function Complex
open GeneralMultibrot
open GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualMarkedPreimageIsolation
open GeneralMultibrot.LittleReturnGeometry
open Classical
namespace GeneralMultibrot.ActualTubeSheetSelection
set_option maxHeartbeats 1500000

/-- Exact complete physical preimage formula for open angular tubes. -/
theorem openTube_preimage {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    (n : ℕ) {a s t ε : ℝ} (hs : 0<s) :
    ((criticalIter d c)^[n]) ⁻¹' openTube hd c a s t ε =
      ⋃ j : ℤ, openTube hd c ((a+j)/(d:ℝ)^n) (s/(d:ℝ)^n) (t/(d:ℝ)^n) (ε/(d:ℝ)^n) := by
  let D : ℝ := (d:ℝ)^n
  have hD : 0<D := by dsimp [D]; positivity
  ext z
  constructor
  · rintro ⟨q,hq,hqz⟩
    have hqpos : 0<q.1 := hs.trans hq.1.1
    have hG : greenPotential d c ((criticalIter d c)^[n] z)=q.1 := by
      rw [← hqz]; exact physicalStrip_green hd hc hqpos
    have hzG : 0<greenPotential d c z := by
      rw [greenPotential_iterate d hd] at hG
      exact pos_of_mul_pos_right (hG ▸ hqpos) hD.le
    obtain ⟨p,hp,_,hpz⟩ := physicalStrip_onto hd hc hzG
    have he : physicalStrip hd c (D*p.1,D*p.2)=physicalStrip hd c q := by
      rw [← physicalStrip_iterate hd hc hp n,hpz,hqz]
    obtain ⟨hh,j,hj⟩ := (physicalStrip_fibers hd hc (show 0<D*p.1 by positivity) hqpos).mp he
    change D*p.1=q.1 at hh
    change q.2=D*p.2+(j:ℝ) at hj
    refine mem_iUnion.mpr ⟨-j,⟨p,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,hpz⟩⟩
    · change s/D<p.1
      exact (div_lt_iff₀ hD).mpr (by rw [mul_comm,hh]; exact hq.1.1)
    · change p.1<t/D
      exact (lt_div_iff₀ hD).mpr (by rw [mul_comm,hh]; exact hq.1.2)
    · change (a+((-j:ℤ):ℝ))/D-ε/D<p.2
      rw [← sub_div,div_lt_iff₀ hD,Int.cast_neg,mul_comm]
      linarith [hq.2.1]
    · change p.2<(a+((-j:ℤ):ℝ))/D+ε/D
      rw [← add_div,lt_div_iff₀ hD,Int.cast_neg,mul_comm]
      linarith [hq.2.2]
  · intro hz
    obtain ⟨j,p,hp,hpz⟩ := mem_iUnion.mp hz
    have hp1 : 0<p.1 := (div_pos hs hD).trans hp.1.1
    let q : ℝ×ℝ := (D*p.1,D*p.2-j)
    have hq : q∈Ioo s t ×ˢ Ioo (a-ε) (a+ε) := by
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
      · exact (div_lt_iff₀ hD).mp hp.1.1 |>.trans_eq (mul_comm _ _)
      · exact (mul_comm _ _).trans_lt ((lt_div_iff₀ hD).mp hp.1.2)
      · have hl := hp.2.1
        change (a+(j:ℝ))/D-ε/D<p.2 at hl
        rw [← sub_div,div_lt_iff₀ hD,mul_comm] at hl
        change a-ε<D*p.2-j
        linarith
      · have hu := hp.2.2
        change p.2<(a+(j:ℝ))/D+ε/D at hu
        rw [← add_div,lt_div_iff₀ hD,mul_comm] at hu
        change D*p.2-j<a+ε
        linarith
    refine ⟨q,hq,?_⟩
    rw [← hpz,physicalStrip_iterate hd hc hp1]
    exact (physicalStrip_fibers hd hc (show 0<q.1 by dsimp [q]; positivity)
      (show 0<D*p.1 by positivity)).mpr ⟨rfl,j,by dsimp [q]; ring⟩

theorem openTube_preconnected {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    {a s t ε : ℝ} (hs : 0<s) :
    IsPreconnected (openTube hd c a s t ε) :=
  (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    ((continuousOn_physicalStrip hd hc).mono (fun q hq => hs.trans hq.1.1))

theorem openTube_subset_closedTube {d : ℕ} (hd : 2≤d) (c : ℂ) (a s t ε : ℝ) :
    openTube hd c a s t ε ⊆ closedTube hd c a s t ε :=
  image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)

/-- A whole physical open lifted sheet is selected by its midpoint ray
    point. No "some root branch" or geometric average is substituted. -/
theorem selected_open_tubes {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    (n : ℕ) {a s t ε : ℝ} (hs : 0<s) (hst : s<t) (hε : 0<ε)
    {V : Set ℂ} {z₀ : ℂ}
    (hV : openTube hd c a s t ε ⊆ V) :
    let W := connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) z₀
    W ∩ (((criticalIter d c)^[n]) ⁻¹' openTube hd c a s t ε) =
      ⋃ j : ℤ,
        if physicalStrip hd c ((s+t)/(2*(d:ℝ)^n),(a+j)/(d:ℝ)^n) ∈ W then
          openTube hd c ((a+j)/(d:ℝ)^n) (s/(d:ℝ)^n) (t/(d:ℝ)^n) (ε/(d:ℝ)^n)
        else ∅ := by
  dsimp only
  let W := connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) z₀
  let D : ℝ := (d:ℝ)^n
  have hD : 0<D := by dsimp [D]; positivity
  let T (j : ℤ) := openTube hd c ((a+j)/D) (s/D) (t/D) (ε/D)
  let m (j : ℤ) := physicalStrip hd c ((s+t)/(2*D),(a+j)/D)
  have hTsub (j : ℤ) : T j ⊆ ((criticalIter d c)^[n]) ⁻¹' openTube hd c a s t ε := by
    rw [openTube_preimage hd hc n hs]
    exact subset_iUnion T j
  have hTcon (j : ℤ) : IsPreconnected (T j) :=
    openTube_preconnected hd hc (div_pos hs hD)
  have hm (j : ℤ) : m j∈T j := by
    have hεD := div_pos hε hD
    have hmEq : (s+t)/(2*D)=(s+t)/2/D := by field_simp
    refine ⟨((s+t)/(2*D),(a+j)/D),⟨⟨?_,?_⟩,⟨by linarith,by linarith⟩⟩,rfl⟩
    · rw [hmEq,div_lt_div_iff_of_pos_right hD]; linarith
    · rw [hmEq,div_lt_div_iff_of_pos_right hD]; linarith
  have hTW (j : ℤ) {z : ℂ} (hz : z∈T j) (hzW : z∈W) : T j⊆W := by
    have hsub := (hTcon j).subset_connectedComponentIn hz
      ((hTsub j).trans (preimage_mono hV))
    rwa [← connectedComponentIn_eq hzW] at hsub
  change W ∩ (((criticalIter d c)^[n]) ⁻¹' openTube hd c a s t ε) =
    ⋃ j : ℤ, if m j∈W then T j else ∅
  ext z; constructor
  · rintro ⟨hzW,hzT⟩
    rw [openTube_preimage hd hc n hs] at hzT
    obtain ⟨j,hzj⟩ := mem_iUnion.mp hzT
    exact mem_iUnion.mpr ⟨j,by rw [ite_eq_left (hTW j hzj hzW (hm j))]; exact hzj⟩
  · intro hz
    obtain ⟨j,hzj⟩ := mem_iUnion.mp hz
    by_cases h : m j∈W
    · rw [ite_eq_left h] at hzj
      exact ⟨hTW j (hm j) h hzj,hTsub j hzj⟩
    · rw [ite_eq_right h] at hzj
      exact hzj.elim


/-- Physical angular deck translation is exact also on the chosen strip
    reference point. -/
theorem physical_turn {d : ℕ} (hd : 2≤d) (c : ℂ) (x a : ℝ) (j : ℤ) :
    physicalStrip hd c (x,a+j)=physicalStrip hd c (x,a) := by
  change ActualDynamicalBoettcher.globalChi d hd c
    (PrimitiveHullInversion.stripExp (x,a+j)) =
    ActualDynamicalBoettcher.globalChi d hd c (PrimitiveHullInversion.stripExp (x,a))
  rw [PrimitiveHullInversion.stripExp_period]

theorem closedTube_turn {d : ℕ} (hd : 2≤d) (c : ℂ) (a s t ε : ℝ) (j : ℤ) :
    closedTube hd c (a+j) s t ε = closedTube hd c a s t ε := by
  ext z; constructor
  · rintro ⟨q,hq,rfl⟩
    refine ⟨(q.1,q.2-j),⟨hq.1,⟨?_,?_⟩⟩,?_⟩
    · linarith [hq.2.1]
    · linarith [hq.2.2]
    · have h := physical_turn hd c q.1 (q.2-j) j
      rw [sub_add_cancel] at h
      exact h.symm
  · rintro ⟨q,hq,rfl⟩
    refine ⟨(q.1,q.2+j),⟨hq.1,⟨?_,?_⟩⟩,physical_turn hd c q.1 q.2 j⟩
    · linarith [hq.2.1]
    · linarith [hq.2.2]

theorem openTube_turn {d : ℕ} (hd : 2≤d) (c : ℂ) (a s t ε : ℝ) (j : ℤ) :
    openTube hd c (a+j) s t ε = openTube hd c a s t ε := by
  ext z; constructor
  · rintro ⟨q,hq,rfl⟩
    refine ⟨(q.1,q.2-j),⟨hq.1,⟨?_,?_⟩⟩,?_⟩
    · linarith [hq.2.1]
    · linarith [hq.2.2]
    · have h := physical_turn hd c q.1 (q.2-j) j
      rw [sub_add_cancel] at h
      exact h.symm
  · rintro ⟨q,hq,rfl⟩
    refine ⟨(q.1,q.2+j),⟨hq.1,⟨?_,?_⟩⟩,physical_turn hd c q.1 q.2 j⟩
    · linarith [hq.2.1]
    · linarith [hq.2.2]

/-- A finite set of deck representatives suffices for the physical source
    tubes, with exact equality of centers modulo whole turns. -/
theorem deck_center_representative {d : ℕ} (hd : 2≤d) (n : ℕ) (a : ℝ) (j : ℤ) :
    ∃ k∈Finset.Ico (0:ℤ) (Int.ofNat (d^n)),∃ l : ℤ,
      (a+j)/(d:ℝ)^n=(a+k)/(d:ℝ)^n+l := by
  let N : ℤ := Int.ofNat (d^n)
  have hN : 0<N := by dsimp [N]; exact_mod_cast (pow_pos (by omega : 0<d) n)
  let k := j%N
  let l := j/N
  have hk : k∈Finset.Ico (0:ℤ) N :=
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ hN.ne',Int.emod_lt_of_pos _ hN⟩
  have he : k+N*l=j := Int.emod_add_mul_ediv _ _
  have hNR : (N:ℝ)=(d:ℝ)^n := by dsimp [N]; norm_cast
  have hD : (d:ℝ)^n≠0 := by positivity
  refine ⟨k,hk,l,?_⟩
  have hj := congrArg (fun m : ℤ => (m:ℝ)) he
  push_cast at hj
  rw [hNR] at hj
  field_simp
  linarith

/-- The actual chosen open tube preimages inside a fixed component are
    captured by finitely many compact closed tubes, provided the selected
    closed tubes lie in a given raw target region. Exact finite deck
    representatives are used, and compactness is proved. -/
theorem selected_tube_compact_capture {d : ℕ} (hd : 2≤d) {c : ℂ} (hc : c∈multibrotSet d)
    (n : ℕ) {a s t ε : ℝ} (hs : 0<s) (hst : s<t) (hε : 0<ε)
    {V D : Set ℂ} {z₀ : ℂ}
    (hV : openTube hd c a s t ε ⊆ V)
    (hCapture : ∀ j∈Finset.Ico (0:ℤ) (Int.ofNat (d^n)),
      physicalStrip hd c ((s+t)/(2*(d:ℝ)^n),(a+j)/(d:ℝ)^n) ∈
        connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) z₀ →
      closedTube hd c ((a+j)/(d:ℝ)^n) (s/(d:ℝ)^n) (t/(d:ℝ)^n) (ε/(d:ℝ)^n) ⊆ D) :
    ∃ K : Set ℂ, IsCompact K ∧ K⊆D ∧
      connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) z₀ ∩
       (((criticalIter d c)^[n]) ⁻¹' openTube hd c a s t ε) ⊆ K := by
  let W := connectedComponentIn (((criticalIter d c)^[n]) ⁻¹' V) z₀
  let P (j : ℤ) := physicalStrip hd c ((s+t)/(2*(d:ℝ)^n),(a+j)/(d:ℝ)^n)
  let T (j : ℤ) := closedTube hd c ((a+j)/(d:ℝ)^n) (s/(d:ℝ)^n) (t/(d:ℝ)^n) (ε/(d:ℝ)^n)
  let J := (Finset.Ico (0:ℤ) (Int.ofNat (d^n))).filter (fun j => P j∈W)
  let K := ⋃ j∈J,T j
  refine ⟨K,Finset.isCompact_biUnion _ (fun j _ => closedTube_compact hd hc (div_pos hs (by positivity))),?_,?_⟩
  · intro z hz
    obtain ⟨j,hj,hzT⟩ := mem_iUnion₂.mp hz
    obtain ⟨hj,hjW⟩ := Finset.mem_filter.mp hj
    exact hCapture j hj hjW hzT
  · intro z hz
    have hsel := selected_open_tubes hd hc n hs hst hε (z₀:=z₀) hV
    rw [hsel] at hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    have hjW : P j∈W := by
      by_contra h
      have hh : physicalStrip hd c ((s+t)/(2*(d:ℝ)^n),(a+j)/(d:ℝ)^n)∉W := h
      rw [ite_eq_right hh] at hj
      exact hj.elim
    have hzT : z∈T j := by
      rw [ite_eq_left hjW] at hj
      exact openTube_subset_closedTube hd c _ _ _ _ hj
    obtain ⟨k,hk,l,hkl⟩ := deck_center_representative hd n a j
    have hPk : P j=P k := by
      dsimp [P]
      rw [hkl,physical_turn]
    have hTk : T j=T k := by
      dsimp [T]
      rw [hkl,closedTube_turn]
    have hkJ : k∈J := Finset.mem_filter.mpr ⟨hk,hPk ▸ hjW⟩
    exact mem_iUnion₂.mpr ⟨k,hkJ,hTk ▸ hzT⟩

end GeneralMultibrot.ActualTubeSheetSelection
