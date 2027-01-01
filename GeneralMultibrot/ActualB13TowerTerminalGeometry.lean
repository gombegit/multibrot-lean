/- Actual terminal petal neighborhoods at each true tower
depth. The E path to the critical value runs in the NEXT
whole physical flower, not in a single point set or in an
independently chosen pseudo-copy. Every forward connector
is in its own old marked open cell; that cell contains
exactly ONE member of the actual finite orbit prefix. -/
module
public import GeneralMultibrot.ActualPhaseABoundedMetricTower
public import GeneralMultibrot.ActualB13FiniteAvoidingTerminalPath
public import GeneralMultibrot.ActualB13OnePunctureLandingClass
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseANestedRefinement GeneralMultibrot.ActualPhaseAFlowerGrowth
open GeneralMultibrot.ActualOldStarCells GeneralMultibrot.LittleReturnGeometry
open GeneralMultibrot.RepellingLandingMotion GeneralMultibrot.ActualB13LandedPathClass
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 3400000
local notation "I₁"=>Icc (0:ℝ) 1
local notation "I₀"=>Ico (0:ℝ) 1

abbrev towerTerminalCell {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n:ℕ)(i:Fin (T.p n)):Set ℂ:=
  cell d hd c (marks d c T.p₀ T.q T.y T.X₀ n) 1 ((T.cell n).sample i)

theorem actual_tower_terminal_flower_in_cell {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hc:c∈RepellingInfinite d)(n:ℕ)(i:Fin (T.p n)):
    T.K n i⊆towerTerminalCell T n i:=
  (actual_state_next_flowers hd (T.qBound n).1 hc (T.yPeriod n) (show (0:ℝ)<1 by norm_num)
    (T.L n) (T.L (n+1)) (T.G n) (T.G (n+1)) (T.cell n) (T.cell (n+1)) (T.nest n) i).2.2.2.2.2.2

theorem actual_tower_terminal_cell_open {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hc:c∈RepellingInfinite d)(n:ℕ)(i:Fin (T.p n)):
    IsOpen (towerTerminalCell T n i):=by
  have hRep:∀x∈marks d c T.p₀ T.q T.y T.X₀ n,∃k,ExactPeriodicPoint d c x k∧1<‖cycleMultiplier d c x k‖:=by
    intro x hx
    obtain ⟨k,_,hp⟩:=(T.cell n).oldPeriods x hx
    exact ⟨k,hp,hc.2.1 _ _ hp.periodic⟩
  exact (cell_properties hd hc.1 (T.cell n).oldFinite hRep (show (0:ℝ)<1 by norm_num)
    ((T.cell n).sampleFree i)).1

theorem actual_tower_value_flower_forward {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n:ℕ)(i:Fin (T.p n)):
    (criticalIter d c)^[i.val] '' T.K n ⟨0,T.p_pos n⟩=T.K n i:=by
  let f:=criticalIter d c
  change f^[i.val] '' (⋃j:Fin (T.q n),f^[j.val*T.p n+0+1] '' littleFill (T.L (n+1)))=
    ⋃j:Fin (T.q n),f^[j.val*T.p n+i.val+1] '' littleFill (T.L (n+1))
  rw[image_iUnion]
  congr 1
  funext j
  rw[image_image]
  congr 1
  funext x
  simp only[Function.comp_apply,←iterate_add_apply]
  rw[show i.val+(j.val*T.p n+0+1)=j.val*T.p n+i.val+1 by omega]

theorem actual_tower_prefix_point_mem_own_flower {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(n:ℕ)(i:Fin (T.p n)):
    criticalOrbit d c (i.val+1)∈T.K n i:=by
  refine mem_iUnion.2 ⟨⟨0,by have:2≤T.q n:=(T.qBound n).1;omega⟩,?_⟩
  exact ⟨0,(T.G (n+1)).zero,by simp[criticalOrbit]⟩

/-- The true finite prefix has exactly its indicated single
point in EACH specified old cell. All other points lie in
the ACTUAL disjoint cells indexed by their own phases. -/
theorem actual_tower_terminal_cell_sole_prefix {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hc:c∈RepellingInfinite d)(n:ℕ)(i:Fin (T.p n)):
    towerTerminalCell T n i ∩ finitePostcritical d c (T.p n)=
      {criticalOrbit d c (i.val+1)}:=by
  apply subset_antisymm
  · rintro z ⟨hz,⟨k,hk,rfl⟩⟩
    let j:Fin (T.p n):=⟨k-1,by have hk1:=hk.1;have hk2:=hk.2;omega⟩
    have hK:k=j.val+1:=by have hk1:=hk.1;dsimp[j];omega
    have hM:criticalOrbit d c k∈towerTerminalCell T n j:=by
      rw[hK]
      exact actual_tower_terminal_flower_in_cell T hc n j (actual_tower_prefix_point_mem_own_flower T n j)
    have he:i=j:=by
      by_contra hne
      exact disjoint_left.1 ((T.cell n).disjoint hne) hz hM
    exact mem_singleton_iff.2 (congrArg (criticalOrbit d c) (hK.trans (congrArg (fun j:Fin (T.p n)=>j.val+1) he.symm)))
  · intro z hz
    have e:z=criticalOrbit d c (i.val+1):=mem_singleton_iff.1 hz
    rw[e]
    exact ⟨actual_tower_terminal_flower_in_cell T hc n i (actual_tower_prefix_point_mem_own_flower T n i),
      ⟨i.val+1,⟨by omega,by have:=i.isLt;omega⟩,rfl⟩⟩

/-- One literal physical g works for all the E_k of this depth
and simultaneously in any prescribed narrower open collar
containing the corresponding NEXT actual flower. -/
theorem actual_tower_terminal_connector {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}
    (T:Tower hd c b B)(hc:c∈RepellingInfinite d)(n:ℕ)
    (W:Fin (T.p (n+1))→Set ℂ)(hW:∀i,IsOpen (W i))
    (hK:∀i,T.K (n+1) i⊆W i):
    let a:=(T.cell (n+2)).y
    ∃g:ℝ→ℂ,LandedPath (horizonPunctures d c (T.p (n+1)))ᶜ a (criticalOrbit d c 1) g∧
      (∀i:Fin (T.p (n+1)),MapsTo ((criticalIter d c)^[i.val]∘g) I₁
        (W i∩towerTerminalCell T (n+1) i)):=
by
  intro a
  let n':=n+1
  let i₀:Fin (T.p n'):=⟨0,T.p_pos n'⟩
  let Q:=T.K n' i₀
  have hGeo:=actual_state_next_flowers hd (T.qBound n').1 hc (T.yPeriod n') (show (0:ℝ)<1 by norm_num)
    (T.L n') (T.L (n'+1)) (T.G n') (T.G (n'+1)) (T.cell n') (T.cell (n'+1)) (T.nest n') i₀
  have ha:a∈Q:=by simpa[a,Q,n',i₀] using hGeo.2.2.1
  have hcQ:criticalOrbit d c 1∈Q:=by simpa[Q,i₀] using actual_tower_prefix_point_mem_own_flower T n' i₀
  obtain ⟨hP,_⟩:=actual_next_state_anchor hd (T.qBound n').1 (T.yPeriod n')
     (T.L n') (T.L (n'+1)) (T.cell n') (T.cell (n'+1))
  have hPer:(criticalIter d c)^[T.p n'] ((criticalIter d c)^[0] a)=(criticalIter d c)^[0] a:=by
    simpa[orbitPoint,a,n'] using hP.periodic.2
  let V:=fun i:Fin (T.p n')=>W i∩towerTerminalCell T n' i
  have hVo(i:Fin (T.p n')):IsOpen (V i):=(hW i).inter (actual_tower_terminal_cell_open T hc n' i)
  have hQMap(i:Fin (T.p n')):MapsTo ((criticalIter d c)^[i.val]) Q (V i):=by
    intro z hz
    have hIm:(criticalIter d c)^[i.val] z∈T.K n' i:=
      actual_tower_value_flower_forward T n' i ▸ mem_image_of_mem _ hz
    exact ⟨hK i hIm,actual_tower_terminal_flower_in_cell T hc n' i hIm⟩
  exact actual_simultaneous_horizon_terminal_connector hd hc (T.p_pos n') hPer
    hGeo.2.1 ha hcQ V hVo hQMap

end GeneralMultibrot.ActualNormalizedFilledEnd
