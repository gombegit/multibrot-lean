/-
A semiconjugate phase map on a true transitive cyclic order lift is
injective unless constant, provided each collapsed pair has a
contiguous fiber on at least one side. No source/target cardinal
matching is assumed: adjacent collapse propagates to every true gap,
then the positive-gap successor chain reaches every phase.
-/
module
public import GeneralMultibrot.CyclicAdjacentTransitivity
public import GeneralMultibrot.ActualShortestPortraitSector

@[expose] public section
open Set Function Filter Topology
open GeneralMultibrot.ActualFixedPortraitTransitive GeneralMultibrot.CyclicAdjacentTransitivity
open GeneralMultibrot.DegreeOneCyclicPeriod GeneralMultibrot.ActualShortestPortraitSector
noncomputable section
namespace GeneralMultibrot.CyclicContiguousFiberInjectivity
set_option maxHeartbeats 2000000

theorem nextGap_unique {Θ:Set ℝ} {a b c:ℝ} (h:NextGap Θ a b) (h':NextGap Θ a c) : b=c := by
  rcases lt_trichotomy b c with he|he|he
  · exact False.elim (h'.2.2.2.2 b h.2.1 ⟨h.2.2.1,he⟩)
  · exact he
  · exact False.elim (h.2.2.2.2 c h'.2.1 ⟨h'.2.2.1,he⟩)

/-- Exact finite cyclic propagation of adjacent fiber collapse.
The abstract inputs match genuine physical order lift, exact all-ray
transitivity and actual contiguous-fiber criterion. Output is equality
modulo one physical turn, so no target period or cardinal is presumed. -/
theorem contiguous_semiconjugacy_injective_mod_turn {β:Type*} {Θ:Set ℝ} {G:ℝ→ℝ}
    {φ:ℝ→β} {g:β→β} {den δ:ℝ} (hden:0<den) (hδ:0<δ)
    (hShift:∀x∈Θ,∀k:ℤ,x+k∈Θ) (hLat:∀x∈Θ,∃k:ℤ,x=(k:ℝ)/den)
    (hMin:∀x y,NextGap Θ x y→δ≤y-x)
    (hMap:MapsTo G Θ Θ) (hMono:StrictMonoOn G Θ)
    (hAdd:∀x∈Θ,∀k:ℤ,G (x+k)=G x+k) (hSurj:∀z∈Θ,∃w∈Θ,G w=z)
    (hOrbit:∀x∈Θ,∀y∈Θ,∃r:ℕ,∃k:ℤ,G^[r] x=y+k)
    (hPeriodic:∀x∈Θ,∀k:ℤ,φ (x+k)=φ x) (hEquiv:∀x∈Θ,φ (G x)=g (φ x))
    (hContig:∀a∈Θ,∀b∈Θ,a<b→b<a+1→φ a=φ b→
      (∀z∈Θ,z∈Ioo a b→φ z=φ a) ∨ (∀z∈Θ,z∈Ioo b (a+1)→φ z=φ a))
    (hNonconst:∃a∈Θ,∃b∈Θ,φ a≠φ b) :
    ∀a∈Θ,∀b∈Θ,φ a=φ b→∃k:ℤ,b=a+k := by
  classical
  intro a ha b hb heq
  by_contra! hDistinct
  obtain ⟨k,hk0,hk1⟩:=normalize_angle_interval a b
  let b':=b+(k:ℝ)
  have hb':b'∈Θ := hShift b hb k
  have hab':a<b' := by
    apply lt_of_le_of_ne hk0
    intro he
    apply hDistinct (-k)
    change a=b+(k:ℝ) at he
    push_cast
    linarith
  have hφb':φ b'=φ a := (hPeriodic b hb k).trans heq.symm
  have hPair:∃x y:ℝ,NextGap Θ x y ∧ φ x=φ y := by
    rcases hContig a ha b' hb' hab' hk1 hφb'.symm with hL|hR
    · obtain ⟨s,hs⟩:=nextGap_exists_lattice hden hShift hLat ha
      have hsb:s≤b' := by
        by_contra! h
        exact hs.2.2.2.2 b' hb' ⟨hab',h⟩
      refine ⟨a,s,hs,?_⟩
      rcases hsb.eq_or_lt with he|he
      · rw [he,hφb']
      · exact (hL s hs.2.1 ⟨hs.2.2.1,he⟩).symm
    · obtain ⟨s,hs⟩:=nextGap_exists_lattice hden hShift hLat hb'
      have ha1:a+1∈Θ := by simpa only [Int.cast_one] using hShift a ha (1:ℤ)
      have hs1:s≤a+1 := by
        by_contra! h
        exact hs.2.2.2.2 (a+1) ha1 ⟨hk1,h⟩
      refine ⟨b',s,hs,?_⟩
      rcases hs1.eq_or_lt with he|he
      · rw [he,hφb']
        symm
        simpa only [Int.cast_one] using hPeriodic a ha (1:ℤ)
      · rw [hφb',hR s hs.2.1 ⟨hs.2.2.1,he⟩]
  obtain ⟨x,y,hGap,hCol⟩:=hPair
  have hStep:∀r:ℕ,∀s t:ℝ,NextGap Θ s t→NextGap Θ (G^[r] s) (G^[r] t) := by
    intro r s t hg
    induction r with
    | zero=>exact hg
    | succ r ih=>rw [Function.iterate_succ_apply',Function.iterate_succ_apply'];exact nextGap_map hMap hMono hShift hAdd hSurj ih
  have hIter:∀r:ℕ,∀z∈Θ,φ (G^[r] z)=g^[r] (φ z) := by
    intro r z hz
    induction r with
    | zero=>rfl
    | succ r ih=>rw [Function.iterate_succ_apply',Function.iterate_succ_apply',hEquiv _ (hMap.iterate r hz),ih]
  have hAllGaps:∀s t:ℝ,NextGap Θ s t→φ s=φ t := by
    intro s t hg
    obtain ⟨r,l,hgl⟩:=hOrbit x hGap.1 s hg.1
    have hGap':NextGap Θ (G^[r] x+(-l:ℤ)) (G^[r] y+(-l:ℤ)) :=
      nextGap_shift hShift (hStep r x y hGap) (-l)
    have he:G^[r] x+(-l:ℤ)=s := by rw [hgl];push_cast;ring
    rw [he] at hGap'
    have hT:G^[r] y+(-l:ℤ)=t := nextGap_unique hGap' hg
    calc φ s=φ (G^[r] x+(-l:ℤ)) := congrArg φ he.symm
         _=φ (G^[r] x) := hPeriodic _ (hMap.iterate r hGap.1) (-l)
         _=g^[r] (φ x) := hIter r x hGap.1
         _=g^[r] (φ y) := by rw [hCol]
         _=φ (G^[r] y) := (hIter r y hGap.2.1).symm
         _=φ (G^[r] y+(-l:ℤ)) := (hPeriodic _ (hMap.iterate r hGap.2.1) (-l)).symm
         _=φ t := congrArg φ hT
  choose S' hS' using fun z:Θ=>nextGap_exists_lattice hden hShift hLat z.2
  let S:ℝ→ℝ:=fun z=>if hz:z∈Θ then S' ⟨z,hz⟩ else z
  have hS:∀z∈Θ,NextGap Θ z (S z) := by
    intro z hz
    have he:S z=S' ⟨z,hz⟩ := by simp [S,hz]
    rw [he];exact hS' ⟨z,hz⟩
  have hSMap:MapsTo S Θ Θ := fun z hz=>(hS z hz).2.1
  have hSStep:∀s t,NextGap Θ s t→NextGap Θ (S s) (S t) := by
    intro s t hg
    rw [nextGap_unique (hS s hg.1) hg]
    exact hS t hg.2.1
  have hSφ:∀z∈Θ,φ (S z)=φ z := fun z hz=>(hAllGaps _ _ (hS z hz)).symm
  have hSIter:∀r:ℕ,∀z∈Θ,φ (S^[r] z)=φ z := by
    intro r z hz
    induction r with
    | zero=>rfl
    | succ r ih=>rw [Function.iterate_succ_apply',hSφ _ (hSMap.iterate r hz),ih]
  obtain ⟨u,hu,v,hv,hne⟩:=hNonconst
  obtain ⟨l,hl0,_⟩:=normalize_angle_interval u v
  obtain ⟨r,hr⟩:=forward_adjacent_reaches hδ hSStep hMin (hS u hu) (v+l) (hShift v hv l) hl0
  have hh:=hSIter r u hu
  rw [hr,hPeriodic v hv l] at hh
  exact hne hh.symm

end GeneralMultibrot.CyclicContiguousFiberInjectivity
