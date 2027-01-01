/- Every genuine period-n physical petal has d actual marked
ordinary directions of its strip. Under its true period return
all d are carried to ONE actual fixed marked direction, via exact
absolute phase powers and regular landing-power injectivity.
No analytic ordinary boundary angle is assumed to be dθ. -/
module
public import GeneralMultibrot.ActualDLFreeSideCollar
public import GeneralMultibrot.ActualDLLevel
public import GeneralMultibrot.ActualDLReturnMarkerPhase
public import GeneralMultibrot.ActualDLPhysicalMarkDegreeFiberChart
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.ActualDLStageGeometry GeneralMultibrot.ActualCompleteRawStrip
open GeneralMultibrot.ActualDLMaximalPruning GeneralMultibrot.ActualDLFreeSideCollar
open GeneralMultibrot.ActualDLReturnMarkerPhase GeneralMultibrot.ActualLandingPhasePeriod
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualDynamicalRaySectors
open GeneralMultibrot.ActualDynamicalSectorSeparation GeneralMultibrot.ActualOldAttachmentTransport
open GeneralMultibrot.ActualRayReturnOrder GeneralMultibrot.ActualRayStripPullback
open GeneralMultibrot.ActualDynamicalBoettcher GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualOrbitPortraitUnlink GeneralMultibrot.DynamicalRays
namespace GeneralMultibrot.ActualDLPeriodicPetalMarkerReturn
set_option maxHeartbeats 2000000

/-- Exact common actual periodic endpoint phase of all d genuine
strip boundary marks. For each vertex choose the endpoint which
returns to the SAME true characteristic phase A. The reserved
periodic vertex then has that same phase by regular injectivity,
not by an arbitrary selection of left endpoints. -/
theorem actual_periodic_petal_marked_return_phases {d n:ℕ}{hd:2≤d}{c y:ℂ}{A B:ℝ}{K:Set ℂ}
    (hc:c∈multibrotSet d)(G:Level (n:=n) hd c y A B K)
    (hY:(criticalIter d c)^[n] y=y)(hAP:(phaseAngle A)^(d^n)=phaseAngle A)(i:Fin n):
    ∃j₀:Fin d,∃R:Fin d→RaySector hd c,
      (R j₀).x=(criticalIter d c)^[i.val] y∧
      (∀j,(R j).x=(G.M i).x j∧((R j).A=(G.M i).L j∨(R j).A=(G.M i).R j))∧
      ∀j,(phaseAngle (R j).A)^(d^n)=phaseAngle (R j₀).A:=by
  classical
  let f:=criticalIter d c
  let M:=G.M i
  let z:=f^[i.val] y
  have hzK:z∈f^[i.val] ''K:=mem_image_of_mem _ G.oldPoint
  have hzF:f^[n-i.val] z=y:=by
    change f^[n-i.val] (f^[i.val] y)=y
    rw[←iterate_add_apply,Nat.sub_add_cancel i.isLt.le];exact hY
  obtain ⟨j₀,hj₀⟩:z∈range M.x:=M.filled_fiber.symm ▸ ⟨hzK,hzF⟩
  have hR(j:Fin d):∃R:RaySector hd c,R.x=M.x j∧(R.A=M.L j∨R.A=M.R j)∧(phaseAngle R.A)^(d^(n-i.val))=phaseAngle A:=by
    let Q:RaySector hd c:=⟨M.x j,M.L j,M.R j,(M.pair_gap j).1.2.2.1,(M.pair_gap j).2,(M.pair_gap j).1.1,(M.pair_gap j).1.2.1⟩
    rcases M.pair_power j with he|he
    · exact ⟨Q,rfl,Or.inl rfl,he.1⟩
    · exact ⟨Q.opp,rfl,Or.inr rfl,he.2⟩
  choose R hR using hR
  have hX:(R j₀).x=z:=(hR j₀).1.trans hj₀
  have hNo:cycleMultiplier d c z (n-i.val)≠0:=by
    intro h
    obtain ⟨r,hr,h0⟩:=(cycleMultiplier_eq_zero_iff hd c z (n-i.val)).1 h
    change f^[r] z=0 at h0
    have hh:f^[n-i.val-r-1] c=y:=by
      calc
        f^[n-i.val-r-1] c=f^[n-i.val-r-1] (f 0):=congrArg _ (show c=f 0 from by change c=(0:ℂ)^d+c;rw[zero_pow (by omega:d≠0),zero_add])
        _=f^[n-i.val-r-1+1] 0:=by rw[iterate_succ_apply]
        _=f^[n-i.val-r-1+1] (f^[r] z):=congrArg _ h0.symm
        _=f^[n-i.val] z:=by rw[←iterate_add_apply,show n-i.val-r-1+1+r=n-i.val by omega]
        _=y:=hzF
    exact G.avoidOrbit _ hh
  let u:ℂ:=(phaseAngle A)^(d^i.val)
  have hu:‖u‖=1:=by simp[u,norm_pow,norm_phaseAngle]
  have hUL:Tendsto (rayPt (fun p=>globalChi d hd p.1 p.2) c u) (𝓝[>] 0) (𝓝 z):=
    image_ray_lands hd (globalChart d hd) hc (norm_phaseAngle A) i.val G.gap.1
  have hUP:u^(d^(n-i.val))=phaseAngle A:=by
    dsimp[u];rw[←pow_mul,←pow_add,Nat.add_sub_cancel' i.isLt.le];exact hAP
  have hPhase:(phaseAngle (R j₀).A)=u:=landing_power_injective hd (globalChart d hd) hc hNo (norm_phaseAngle _) hu
    (hX ▸ (R j₀).Al) hUL ((hR j₀).2.2.trans hUP.symm)
  refine ⟨j₀,R,hX,fun j=>⟨(hR j).1,(hR j).2.1⟩,?_⟩
  intro j
  calc
    (phaseAngle (R j).A)^(d^n)=((phaseAngle (R j).A)^(d^(n-i.val)))^(d^i.val):=by rw[←pow_mul,←pow_add,Nat.sub_add_cancel i.isLt.le]
    _=u:=by rw[(hR j).2.2]
    _=phaseAngle (R j₀).A:=hPhase.symm

/-- Physical period-petal strip directions exhaust all possible
outside attachment directions of its true pruned tree, and under
the true return all their actual ray profiles share the fixed mark.
The local complement-cover theorem now yields the exact complete
ordinary boundary fibre, without postulating it. -/
theorem actual_periodic_petal_fixed_ordinary_marks {d n:ℕ}{hd:2≤d}{c y:ℂ}{A B:ℝ}{K:Set ℂ}
    (hc:c∈multibrotSet d)(G:Level (n:=n) hd c y A B K)
    (hY:(criticalIter d c)^[n] y=y)(hAP:(phaseAngle A)^(d^n)=phaseAngle A)(i:Fin n)
    {T:Set ℂ}(hKi:IsCompact ((criticalIter d c)^[i.val] ''K))
    (hKiG:((criticalIter d c)^[i.val] ''K)⊆filledJuliaSet d c)
    (hTG:T⊆filledJuliaSet d c)(hTW:T∩G.W i⊆((criticalIter d c)^[i.val] ''K))
    {φ θ:ℂ→ℂ}(E:ExteriorPair ((criticalIter d c)^[i.val] ''K) φ θ):
    ∃(p:Fin d→ℂ)(j₀:Fin d)(R:Fin d→RaySector hd c),Injective p∧(∀j,‖p j‖=1)∧
      (∀j,(R j).x=(G.M i).x j∧
        Tendsto (θ∘completedRay hd c (R j).A (R j).x) (𝓝[>] 0) (𝓝 (p j))∧
        Tendsto (θ∘((criticalIter d c)^[n])∘completedRay hd c (R j).A (R j).x) (𝓝[>] 0) (𝓝 (p j₀)))∧
      (∀u∈closure (θ ''(T\((criticalIter d c)^[i.val] ''K))),‖u‖=1→u∈range p):=by
  obtain ⟨p,hP,hPN,hPL,hPC,_⟩:=actual_tree_free_ordinary_sides hd hc (G.M i) hKi hKiG hTG hTW E
  obtain ⟨j₀,R,_,hR,hPower⟩:=actual_periodic_petal_marked_return_phases hc G hY hAP i
  have hL(j:Fin d):Tendsto (θ∘completedRay hd c (R j).A (R j).x) (𝓝[>] 0) (𝓝 (p j)):=by
    rw[(hR j).1];rcases (hR j).2 with h|h
    · rw[h];exact (hPL j).1
    · rw[h];exact (hPL j).2
  exact ⟨p,j₀,R,hP,hPN,fun j=>⟨(hR j).1,hL j,actual_return_marker_target_limit hc (R j₀) (R j) (hPower j) (hL j₀)⟩,hPC⟩

end GeneralMultibrot.ActualDLPeriodicPetalMarkerReturn
