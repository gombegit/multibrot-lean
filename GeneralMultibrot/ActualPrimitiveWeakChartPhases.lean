/- Weak chart closure: finite actual phase exclusions follow from
strict exclusions on one common normalized trapped compact set.
No connected filled set at the limit is assumed. SOURCE ONLY. -/
module
public import GeneralMultibrot.ActualPrimitiveLinkedFrequentClosure
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open scoped Classical
open GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveLinkedPaths
open GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveLinkedFrequentClosure
namespace GeneralMultibrot.ActualPrimitiveWeakChartPhases
set_option autoImplicit false
set_option maxHeartbeats 3000000

/-- Bounded physical target and one nonzero normalized point in it
prevent normalized return scale from degenerating at closure. -/
theorem actual_weak_scale_nonzero {A:ℂ→ℂ}(hA:Continuous A)
    {c w:ℂ}(hw:w≠0){R:ℝ}(hR:0<R)
    (hFr:∃ᶠ x in 𝓝 c,A x≠0∧‖w/A x‖<R):A c≠0:=by
  intro hZero
  have hPos:0<‖w‖/R:=div_pos (norm_pos_iff.2 hw) hR
  have hNear:∀ᶠ x in 𝓝 c,‖A x‖<‖w‖/R:=
    hA.continuousAt.norm.eventually_lt_const (by simpa[hZero] using hPos)
  obtain ⟨x,⟨hx,hxB⟩,hsmall⟩:=(hFr.and_eventually hNear).exists
  have hden:0<‖A x‖:=norm_pos_iff.2 hx
  rw[norm_div,div_lt_iff₀ hden] at hxB
  have hother:‖A x‖*R<‖w‖:=(lt_div_iff₀ hR).1 hsmall
  exact (not_lt_of_ge (by simpa[mul_comm] using hother.le)) hxB

/-- The fixed normalized trap preserves separation of EVERY
intermediate physical phase from the literal weak target. -/
theorem actual_weak_phase_exclusion {d p:ℕ}{c:ℂ}
    (A:ℂ→ℂ)(hA:Continuous A)(hAc:A c≠0)
    (Q T E:Set ℂ)(hQ:IsOpen Q)
    (hTrap:∀z∈E,A c*z∈T)
    (hFr:∃ᶠ x in 𝓝 c,∀i:ℕ,0 < i → i<p→∀w∈T,
      A x*((criticalIter d x)^[i]) (w/A x)∉closure Q):
    ∀i:ℕ,0 < i → i<p→Disjoint (((criticalIter d c)^[i]) ''E) (target A Q c):=by
  intro i hi hip
  rw[disjoint_left]
  rintro _ ⟨z,hz,rfl⟩ hTarget
  let w:=A c*z
  have hw:w∈T:=hTrap z hz
  have hDiv:w/A c=z:=by dsimp[w];rw[mul_comm,mul_div_cancel_right₀ _ hAc]
  let g:ℂ→ℂ:=fun x=>A x*((criticalIter d x)^[i]) (w/A x)
  have hCont:ContinuousAt g c:=hA.continuousAt.mul
    ((continuous_orbitPoint_joint d i).continuousAt.comp
      (continuousAt_id.prodMk (continuousAt_const.div hA.continuousAt hAc)))
  have hgc:g c∈Q:=by
    change A c*((criticalIter d c)^[i]) (w/A c)∈Q
    rw[hDiv]
    exact hTarget
  obtain ⟨x,hx,hQx⟩:=(hFr.and_eventually (hCont.eventually_mem (hQ.mem_nhds hgc))).exists
  exact hx i hi hip w hw (subset_closure hQx)

/-- Actual weak chart source from a genuine open, trapped selected
critical preimage E and a fixed target; phase disjointness is not
assumed, but is derived from the strict open samples. -/
def actual_weak_admissible_source {d p:ℕ}{c:ℂ}
    (A:ℂ→ℂ)(hA:Continuous A)(hAc:A c≠0)
    (Q T E:Set ℂ)(hQ:IsOpen Q)(hEo:IsOpen E)
    (hInner:E⊆target A Q c)(hZero:(0:ℂ)∈E)
    (hRet:MapsTo ((criticalIter d c)^[p]) E (target A Q c))
    (hTrap:∀z∈E,A c*z∈T)
    (hFr:∃ᶠ x in 𝓝 c,∀i:ℕ,0 < i → i<p→∀w∈T,
      A x*((criticalIter d x)^[i]) (w/A x)∉closure Q):
    AdmissibleSource d p c :=
  ⟨E,target A Q c,hEo,hQ.preimage (continuous_const.mul continuous_id),
    hInner,hZero,actual_weak_phase_exclusion A hA hAc Q T E hQ hTrap hFr,hRet⟩

/-- Near-class open samples already carry the same link. Taking
the normalized trap point w=0 gives intermediate marked-point
avoidance on those SAME nearby samples. -/
theorem actual_weak_frequently_link_from_phases {d p:ℕ}{c a:ℂ}
    (A:ℂ→ℂ)(Q T:Set ℂ)(hZero:(0:ℂ)∈T)
    (hFr:∃ᶠ x in 𝓝 c,Linked d p x (target A Q x) a∧
      ∀i:ℕ,0 < i → i<p→∀w∈T,A x*((criticalIter d x)^[i]) (w/A x)∉closure Q):
    ∃ᶠ x in 𝓝 c,Linked d p x (target A Q x) a∧
      ∀i:Fin p,0 < i.val → criticalOrbit d x i.val∉target A Q x:=by
  apply hFr.mono
  rintro x ⟨hx,hPhase⟩
  refine ⟨hx,?_⟩
  intro i hi hM
  have hBad:=hPhase i.val hi i.isLt 0 hZero
  rw[zero_div] at hBad
  exact hBad (subset_closure hM)

end GeneralMultibrot.ActualPrimitiveWeakChartPhases
