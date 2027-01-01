/-
Private general-degree Multibrot. Exact orbit permutation of the new
satellite dividing marks, old host exclusivity, and the actual global
characteristic gap identity of the reserved raw value strip.
-/
module
public import GeneralMultibrot.ActualPhaseARefinementFromCritical
public import GeneralMultibrot.ActualRelativeOldMarkExclusion
public import GeneralMultibrot.ActualRawStripRelativeFiber

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.ActualOldStarMarks
open GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualSharedChildGapMark GeneralMultibrot.ActualDynamicalRayOrder
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.ActualFixedPortraitTransitive
open GeneralMultibrot.ActualShortestPortraitSector GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.DynamicalRays GeneralMultibrot.RepellingLandingMotion
noncomputable section
namespace GeneralMultibrot.ActualPhaseAOrbitCellIncidence
set_option maxHeartbeats 2000000

theorem actual_new_mark_orbit_permutation {d p :ℕ} (hd:2≤d) {c y:ℂ} (hp:ExactPeriodicPoint d c y p) :
    let Y:=range (fun i:Fin p=>(criticalIter d c)^[i.val] y)
    Y.Finite ∧ Y⊆filledJuliaSet d c ∧
    (∀k:ℕ,MapsTo ((criticalIter d c)^[k]) Y Y)∧
    (∀k:ℕ,InjOn ((criticalIter d c)^[k]) Y) := by
  dsimp only
  let f:=criticalIter d c
  let Y:=range (fun i:Fin p=>f^[i.val] y)
  have hP (z:ℂ) (hz:z∈Y):f^[p] z=z:=by
    obtain ⟨i,rfl⟩:=hz
    exact (hp.periodic.iterate i.val).2
  have hAll (z:ℂ) (hz:z∈Y) (j:ℕ):f^[p*j] z=z:=by
    rw [iterate_mul];exact Function.iterate_fixed (hP z hz) j
  refine ⟨finite_range _,?_,?_,?_⟩
  · intro z hz
    have hB:∀j:ℕ,f^[j] z=f^[j%p] z:=by
      intro j
      have e:PeriodicPointOfPeriod d c z p:=⟨hp.1,hP z hz⟩
      exact orbitPoint_mod_period e j
    change Bornology.IsBounded (range fun j:ℕ=>f^[j] z)
    apply (finite_range (fun j:Fin p=>f^[j.val] z)).isBounded.subset
    rintro _ ⟨j,rfl⟩
    exact ⟨⟨j%p,Nat.mod_lt _ hp.1⟩,(hB j).symm⟩
  · intro k z hz
    obtain ⟨i,rfl⟩:=hz
    change f^[k] (f^[i.val] y)∈Y
    rw [←iterate_add_apply]
    exact ⟨⟨(k+i.val)%p,Nat.mod_lt _ hp.1⟩,(orbitPoint_mod_period hp.periodic _).symm⟩
  · intro k z hz w hw he
    have hK:k≤p*(k+1):=by
      calc
        k≤k+1:=Nat.le_succ k
        _=1*(k+1):=by simp
        _≤p*(k+1):=Nat.mul_le_mul_right _ (show 1≤p from hp.1)
    have e:=congrArg (f^[p*(k+1)-k]) he
    change f^[p*(k+1)-k] (f^[k] z)=f^[p*(k+1)-k] (f^[k] w) at e
    rw [←iterate_add_apply,←iterate_add_apply,Nat.sub_add_cancel hK,hAll z hz,hAll w hw] at e
    exact e

/-- A genuine new mark contained in the closed host and not an old
cut center actually belongs to the OPEN host. All other marked little
filled phases in their disjoint closed cells miss it. -/
theorem actual_new_mark_only_in_own_host {d:ℕ} (hd:2≤d) {c:ℂ}
    (hc:c∈multibrotSet d) {H:ℝ} (hH:0<H) {X:Set ℂ} (hX:X.Finite)
    (hXRep:∀x∈X,∃p,ExactPeriodicPoint d c x p∧1<‖cycleMultiplier d c x p‖)
    {ι:Type*} {a b:ι→ℂ} {K:ι→Set ℂ}
    (ha:∀i,a i∉truncatedCuts d hd c X H)
    (hKglob:∀i,K i⊆filledJuliaSet d c)
    (hKcl:∀i,K i⊆closure (cell d hd c X H (a i)))
    (hDis:Pairwise (fun i j=>Disjoint (cell d hd c X H (a i)) (cell d hd c X H (a j))))
    (hCov:(⋃i,cell d hd c X H (a i))=(truncatedCuts d hd c X H)ᶜ)
    (hbK:∀i,b i∈K i) (hbX:∀i,b i∉X) :
    (∀i,b i∈cell d hd c X H (a i)) ∧ ∀i j,i≠j→b j∉K i := by
  classical
  let Ω:=fun i=>cell d hd c X H (a i)
  have hΩ(i:ι):IsOpen (Ω i):=(cell_properties hd hc hX hXRep hH (ha i)).1
  have hbNo(i:ι):b i∉truncatedCuts d hd c X H:=by
    intro he
    rcases he with he|he
    · obtain ⟨x,hx,hxS⟩:=mem_iUnion₂.1 he
      obtain ⟨p,hp,hRep⟩:=hXRep x hx
      have hCut:=star_filled_inter hd hc (full_phases_finite_nonempty hd hc hp hRep).2
      have e:b i∈({x}:Set ℂ):=hCut ▸ (show b i∈filledJuliaSet d c∩star d hd c x from ⟨hKglob i (hbK i),hxS⟩)
      exact hbX i ((mem_singleton_iff.1 e).symm ▸ hx)
    · have e:=greenPotential_zero_of_mem_filled hd (hKglob i (hbK i))
      change H≤greenPotential d c (b i) at he
      linarith
  have hMem(i:ι):b i∈Ω i:=by
    have e:b i∈⋃j,Ω j:=hCov.symm ▸ hbNo i
    obtain ⟨j,hj⟩:=mem_iUnion.1 e
    by_cases h:j=i
    · exact h ▸ hj
    · have hCl:=hKcl i (hbK i)
      obtain ⟨w,hw⟩:=(mem_closure_iff_nhds.1 hCl) (Ω j) ((hΩ j).mem_nhds hj)
      exact (disjoint_left.1 (hDis (Ne.symm h)) hw.2 hw.1).elim
  refine ⟨hMem,?_⟩
  intro i j hij hz
  have hCl:=hKcl i hz
  obtain ⟨w,hw⟩:=(mem_closure_iff_nhds.1 hCl) (Ω j) ((hΩ j).mem_nhds (hMem j))
  exact disjoint_left.1 (hDis hij) hw.2 hw.1

/-- The actual reserved value raw pair selects exactly the true global
characteristic sector. It contains the punctured value little fill,
and the genuine critical value c lies on that side. -/
theorem actual_global_value_raw_sector {d n:ℕ} (hd:2≤d) {c y:ℂ} (hc:c∈RepellingInfinite d)
    (hp:ExactPeriodicPoint d c y n) {A B H:ℝ}
    (hGap:NextGap (landingAngles d hd c y) A B) (hB1:B<A+1)
    (hcS:c∈inside hd c y A B)
    {K W:Set ℂ} (M:MarkedStrip hd c n y A B H K W)
    {r:Fin d} (hr:M.x r=y) (hcK:c∈K) :
    inside hd c y (M.L r) (M.R r)=inside hd c y A B ∧ K\{y}⊆inside hd c y A B := by
  have hNo:=critical_orbit_cannot_meet_preperiodic hc (m:=0) hp.1
    (by simpa only [orbitPoint,iterate_zero,id_eq] using hp.periodic.2)
  have hcN:c≠y:=by
    have e:criticalOrbit d c 1=c:=by
      change (0:ℂ)^d+c=c
      rw [zero_pow (by omega),zero_add]
    rw [←e];exact hNo 1
  have hG:NextGap (landingAngles d hd c y) (M.L r) (M.R r):=
    Eq.mp (congrArg (fun z:ℂ=>NextGap (landingAngles d hd c z) (M.L r) (M.R r)) hr) (M.pair_gap r).1
  have hIn:K\{y}⊆inside hd c y (M.L r) (M.R r):=
    Eq.mp (congrArg (fun z:ℂ=>K\{z}⊆inside hd c z (M.L r) (M.R r)) hr) (M.puncture_inward r)
  have hEq:=actual_shared_adjacent_gap_sectors_equal hd hc.1 hG (M.pair_gap r).2 hGap hB1
    ⟨c,hIn ⟨hcK,hcN⟩,hcS⟩
  exact ⟨hEq,hEq ▸ hIn⟩

end GeneralMultibrot.ActualPhaseAOrbitCellIncidence
