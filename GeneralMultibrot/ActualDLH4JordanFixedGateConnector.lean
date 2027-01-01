/-
A true Jordan old cell supplies a terminal beta neighborhood
whose inner intersection admits a connector staying in the
SAME old host until beta itself, rather than an arbitrary round
straight connector crossing a cut. This neighborhood can be
chosen inside any prescribed actual local inverse domain.
-/
module
public import GeneralMultibrot.ActualJordanRadialRetraction
public import GeneralMultibrot.ActualDLReferenceHostSplit
@[expose] public section
open Set Filter Topology Function Complex Metric unitInterval
open GeneralMultibrot.ActualJordanRadialRetraction
noncomputable section
namespace GeneralMultibrot.ActualDLRealAttachment

theorem actual_H4_jordan_fixed_gate_neighborhood {Ω U:Set ℂ}
    (hΩ:TauCeti.IsJordanDomain Ω)(hU:IsOpen U){β:ℂ}(hβ:β∈frontier Ω)(hβU:β∈U):
    ∃O:Set ℂ,IsOpen O∧β∈O∧closure O⊆U∧
      ∀v∈Ω∩closure O,∃γ:Path v β,
        (∀t:I,γ t∈closure O)∧(∀t:I,t<1→γ t∈Ω):=by
  obtain ⟨C⟩:=disk_coordinates_exists hΩ
  let x:=C.e.symm β
  have hx:‖x‖=1:=(C.circle_iff β).1 hβ
  obtain ⟨R,hR,hRU⟩:=Metric.isOpen_iff.mp (hU.preimage C.e.continuous) x
    (by change C.e x∈U;rw [C.e.apply_symm_apply];exact hβU)
  let r:=R/2
  have hr:0<r:=half_pos hR
  let O:=C.e ''ball x r
  have hOo:IsOpen O:=C.e.isOpenMap _ isOpen_ball
  have hOcl:closure O=C.e ''closedBall x r:=by
    rw [←C.e.image_closure,closure_ball _ hr.ne']
  refine ⟨O,hOo,⟨x,mem_ball_self hr,C.e.apply_symm_apply _⟩,?_,?_⟩
  · rw [hOcl]
    rintro _ ⟨u,hu,rfl⟩
    exact hRU (mem_ball.mpr ((mem_closedBall.mp hu).trans_lt (half_lt_self hR)))
  · intro v hv
    let w:=C.e.symm v
    have hw:‖w‖<1:=(C.inside_iff v).1 hv.1
    have hwr:w∈closedBall x r:=by
      obtain ⟨u,hu,he⟩:=hOcl ▸ hv.2
      have he':u=w:=by dsimp only [w]; rw [←he,C.e.symm_apply_apply]
      exact he' ▸ hu
    let γ:Path v β:=((Path.segment w x).map C.e.continuous).cast
      (C.e.apply_symm_apply _).symm (C.e.apply_symm_apply _).symm
    refine ⟨γ,?_,?_⟩
    · intro t
      rw [hOcl]
      have hseg:Path.segment w x t∈closedBall x r:=by
        apply (convex_closedBall x r).segment_subset hwr (mem_closedBall_self hr.le)
        rw [←Path.range_segment];exact mem_range_self _
      exact ⟨_,hseg,rfl⟩
    · intro t ht
      have ht':(t:ℝ)<1:=ht
      have ht0:0≤(t:ℝ):=t.2.1
      have hn:‖Path.segment w x t‖<1:=by
        have he:Path.segment w x t=(1-(t:ℝ)) • w+(t:ℝ) • x:=by
          simp [Path.segment_apply,AffineMap.lineMap_apply_module]
        rw [he]
        calc
          ‖(1-(t:ℝ)) • w+(t:ℝ) • x‖ ≤ ‖(1-(t:ℝ)) • w‖+‖(t:ℝ) • x‖:=norm_add_le _ _
          _ = (1-(t:ℝ))*‖w‖+(t:ℝ)*1:=by rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),Real.norm_of_nonneg ht0,hx]
          _ < 1:=by nlinarith [mul_pos (sub_pos.mpr ht') (sub_pos.mpr hw)]
      exact C.inside ▸ (show γ t∈C.e '' ball 0 1 from ⟨_,mem_ball_zero_iff.mpr hn,rfl⟩)

/-- First contact at the actual closed terminal beta neighborhood.
The acquired point is still in the open host because the path
approaches the boundary of the neighborhood from outside its
closure. Source and target are the same matched return prefix. -/
theorem actual_H4_first_hit_closed_gate {O Ωs Ωt Ws Wt D E:Set ℂ}
    {β p q:ℂ}{F:ℂ→ℂ}(hO:IsOpen O)(hβ:β∈O)(hq:q∉closure O)
    (hE:closure O⊆E)
    (hWs:∀z∈Ws,F z∉O→z∈Ωs)(hWt:∀z∈Wt,z∉O→z∈Ωt)
    (hD:∀z∈Ws,F z∈closure O→z∈D)
    (Γ:Path p β)(Λ:Path q β)
    (hPath:∀t:I,Γ t∈Ws∧Λ t∈Wt∧F (Γ t)=Λ t):
    ∃t:I,0<t∧t<1∧Λ t∈closure O∩Ωt∧Γ t∈D∧Λ t∈E∧
      ∀u:I,(Γ.subpath 0 t) u∈Ωs∧(Λ.subpath 0 t) u∈Ωt∧
        F ((Γ.subpath 0 t) u)=(Λ.subpath 0 t) u:=by
  let P:=(closure O)ᶜ
  have hPo:IsOpen P:=isClosed_closure.isOpen_compl
  have h0:Λ.extend 0∈P:=by simpa [P] using hq
  have h1:Λ.extend 1∉P:=by
    rw [Path.extend_one];exact fun h=>h (subset_closure hβ)
  obtain ⟨T,hT,hT0,hTout,hTcl,hPrior⟩:=hPo.exists_first_exit Λ.continuous_extend.continuousOn h0
    ⟨1,⟨zero_le_one,le_rfl⟩,h1⟩
  let t:I:=⟨T,hT⟩
  have htCl:Λ t∈closure O:=by
    rw [Path.extend_apply _ hT] at hTout
    exact not_not.mp hTout
  have hNo:Λ t∉O:=by
    rw [Path.extend_apply _ hT] at hTcl
    have hSub:closure P⊆Oᶜ:=closure_minimal (fun w hw h=>hw (subset_closure h)) hO.isClosed_compl
    exact hSub hTcl
  have ht1:t<1:=lt_of_le_of_ne t.2.2 (fun he=>hNo (by rw [he,Λ.target];exact hβ))
  have hBefore(u:I)(hu:u≤t):Λ u∉O:=by
    rcases lt_or_eq_of_le hu with h|h
    · have he:=hPrior (u:ℝ) ⟨u.2.1,h⟩
      rw [Path.extend_apply _ u.2] at he
      exact fun m=>he (subset_closure m)
    · exact h ▸ hNo
  refine ⟨t,hT0,ht1,⟨htCl,hWt _ (hPath t).2.1 hNo⟩,
    hD _ (hPath t).1 ((hPath t).2.2.symm ▸ htCl),hE htCl,?_⟩
  intro u
  let v:=Icc.convexComb (0:I) t u
  have hv:v≤t:=Icc.convexComb_le (unitInterval.nonneg t) u
  change Γ v∈Ωs∧Λ v∈Ωt∧F (Γ v)=Λ v
  exact ⟨hWs _ (hPath v).1 ((hPath v).2.2.symm ▸ hBefore v hv),
    hWt _ (hPath v).2.1 (hBefore v hv),(hPath v).2.2⟩
end GeneralMultibrot.ActualDLRealAttachment
