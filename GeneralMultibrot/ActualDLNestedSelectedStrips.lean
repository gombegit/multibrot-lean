/-
The selected finer strips really lie inside the older physical
phase strip. This is derived from genuine nested characteristic
sectors, old ray-star exclusions, filled-petal nesting and the
exact remaining-iterate arithmetic.
-/
module
public import GeneralMultibrot.ActualDLLevel
public import GeneralMultibrot.ActualDLActualTree
public import GeneralMultibrot.ActualRawStripNesting
public import GeneralMultibrot.ActualSelectedDiskCapture
public import GeneralMultibrot.ActualNestedCharacteristicFromHybrid
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualCompleteRawStrip GeneralMultibrot.ActualDLActualTree
open GeneralMultibrot.ActualRawStripNesting GeneralMultibrot.ActualSelectedDiskCapture
open GeneralMultibrot.ActualOldStarMarks GeneralMultibrot.ActualOrbitPortraitUnlink
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualDynamicalRaySectors GeneralMultibrot.DynamicalRays GeneralMultibrot.ActualMarkedRayCuts
open GeneralMultibrot.ActualCoLandingPeriod GeneralMultibrot.ActualRayReturnOrder
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualOldAttachmentTransport GeneralMultibrot.ActualDynamicalBoettcher
open GeneralMultibrot.ActualRawSectorTarget GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldCriticalGate
namespace GeneralMultibrot.ActualDLNestedSelectedStrips
set_option maxHeartbeats 1500000

/-- All actual fine residue strips nest in their corresponding old
strip, without assuming raw-domain nesting as an independent
certificate. Both characteristic sectors and both actual nested
filled sets are retained. -/
theorem actual_DL_nested_selected_strips {d n N:ℕ}{hd:2≤d}{c x y:ℂ}{A B C D:ℝ}{K L:Set ℂ}
    (hc:c∈multibrotSet d)
    (G:Level (n:=n) hd c x A B K)(H:Level (n:=N) hd c y C D L)
    (hnN:n∣N)(hKL:L⊆K)(hLc:IsPreconnected L)
    (hNest:inside hd c y C D⊆inside hd c x A B):
    ∀j:Fin N,H.W j⊆G.W ⟨j.val%n,Nat.mod_lt _ G.pos⟩:=by
  let f:=criticalIter d c
  obtain ⟨q,rfl⟩:=hnN
  intro j
  let i:Fin n:=⟨j.val%n,Nat.mod_lt _ G.pos⟩
  let a:=j.val/n
  have ha:a<q:=by
    dsimp[a]
    apply (Nat.div_lt_iff_lt_mul G.pos).2
    simpa only[Nat.mul_comm q n] using j.isLt
  have hji:j.val=a*n+i.val:=by
    dsimp[a,i]
    calc
      j.val=j.val%n+n*(j.val/n):=(Nat.mod_add_div j.val n).symm
      _=j.val/n*n+j.val%n:=by ring
  have hLe:n-i.val≤n*q-j.val:=by
    have he:j.val+(n-i.val)=(a+1)*n:=by
      rw[hji,Nat.add_assoc, Nat.add_sub_of_le i.isLt.le,Nat.add_mul,one_mul]
    have hh:(a+1)*n≤n*q:=by rw[Nat.mul_comm n q];exact Nat.mul_le_mul_right n (by omega)
    omega
  let k:=n*q-j.val-(n-i.val)
  have hk:n*q-j.val=(n-i.val)+k:=by dsimp[k];omega
  let M:=G.M i
  let M':=H.M j
  have hCsub:f^[j.val] ''L⊆f^[i.val] ''K:=by
    rintro _ ⟨z,hz,rfl⟩
    exact iterate_mem_phase_mod G (hKL hz) j.val
  have hCcon:IsPreconnected (f^[j.val] ''L):=hLc.image _ (return_continuous d c _).continuousOn
  have hCne:(f^[j.val] ''L).Nontrivial:=by
    obtain ⟨z,hz,hzNe⟩:=H.nontrivial
    have hLne:L.Nontrivial:=⟨z,hz,y,H.oldPoint,hzNe⟩
    obtain ⟨w,hw,hwne⟩:=(hLc.infinite_of_nontrivial hLne).exists_notMem_finite
      (actual_iterate_fiber_finite hd c (f^[j.val] y) j.val)
    exact ⟨f^[j.val] w,mem_image_of_mem _ hw,f^[j.val] y,mem_image_of_mem _ H.oldPoint,hwne⟩
  have hMeet:(H.W j∩G.W i).Nonempty:=
    actual_nested_phase_raw_strips_meet (c:=c) hd hCsub hCcon hCne M.punctured_source M'.punctured_source
  have hAvoid:Disjoint (star d hd c (f^[k] x)) (sectorBelow hd c C D 1 y):=by
    refine disjoint_left.2 ?_
    intro z hz hzS
    obtain ⟨u,hu,huRay⟩:=mem_iUnion₂.1 hz
    obtain ⟨θ,hθ⟩:=exists_real_angle hu.1
    have hLand:θ∈landingAngles d hd c (orbitPoint d c x k):=by
      change Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c (phaseAngle θ)) _ _
      rw[hθ];exact hu.2
    have hRay:z∈actualClosedRay hd c θ (orbitPoint d c x k):=by rw[closedRay_phase_eq,hθ];exact huRay
    exact disjoint_left.1 (G.avoid k θ hLand) hRay (hNest hzS.1)
  have hHeight:(1:ℝ)/(d:ℝ)^((n-i.val)+k)≤1/(d:ℝ)^(n-i.val):=by
    have hdR:0<(d:ℝ):=by positivity
    have hd1:1≤(d:ℝ):=by exact_mod_cast (show 1≤d by omega)
    rw[one_div_le_one_div (pow_pos hdR _) (pow_pos hdR _)]
    exact pow_le_pow_right₀ hd1 (by omega)
  have hx(j:Fin d):f^[n-i.val] (M.x j)=x:=by
    have h:M.x j∈{z|z∈closure (G.W i)∧f^[n-i.val] z=x}:=M.boundary_fiber ▸ mem_range_self j
    exact h.2
  have hEqOld:connectedComponentIn ((f^[n-i.val]) ⁻¹' (sectorBelow hd c A B 1 x)) (f^[i.val] c)=
      {z|greenPotential d c z<1/(d:ℝ)^(n-i.val)}∩⋂j,inside hd c (M.x j) (M.L j) (M.R j):=
    (G.raw i).symm.trans M.exact_source
  have hMeet':(connectedComponentIn ((f^[n-i.val+k])⁻¹'(sectorBelow hd c C D 1 y)) (f^[j.val] c)∩
    connectedComponentIn ((f^[n-i.val])⁻¹'(sectorBelow hd c A B 1 x)) (f^[i.val] c)).Nonempty:=by
    rw[←G.raw i,←hk,←H.raw j]
    exact hMeet
  have h:=actual_raw_strip_nested_from_ray_marks hd hc G.gap.1 G.gap.2.1 hx M.pair_power hEqOld hHeight hAvoid hMeet'
  rw[←G.raw i,←hk,←H.raw j] at h
  exact h

end GeneralMultibrot.ActualDLNestedSelectedStrips
