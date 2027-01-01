/- Actual disk and finitely punctured disk hyperbolic density,
curvature difference, and isolated puncture gradient. This prepares
Drach's area gain law without postulating a disk area theorem. -/
module
public import GeneralMultibrot.ActualHyperbolicPunctureCurvature

@[expose] public section
noncomputable section
open Set Filter Topology Complex Metric Function MeasureTheory
open scoped Real
namespace GeneralMultibrot.ActualDiskPunctureCurvature
open GeneralMultibrot.UnboundedCuspTheory
open GeneralMultibrot.UnboundedPuncturedArea (V W_sub)
open GeneralMultibrot.ActualHyperbolicPunctureCurvature
open GeneralMultibrot.CanonicalGauss
set_option maxHeartbeats 3000000

abbrev D:Set ℂ:=ball 0 1
def P (Q:Finset ℂ):Set ℂ:=Dᶜ∪(Q:Set ℂ)
def X (Q:Finset ℂ):Set ℂ:=D\(Q:Set ℂ)
def u (Q:Finset ℂ)(z:ℂ):ℝ:=Real.log (lam (X Q) z)-Real.log (lam D z)

theorem X_eq (Q:Finset ℂ):X Q=(P Q)ᶜ:=by ext z;simp [X,P]

theorem P_closed (Q:Finset ℂ):IsClosed (P Q):=isOpen_ball.isClosed_compl.union Q.finite_toSet.isClosed

theorem X_open (Q:Finset ℂ):IsOpen (X Q):=isOpen_ball.sdiff Q.finite_toSet.isClosed

theorem X_nonempty (Q:Finset ℂ):(X Q).Nonempty:=by
  by_contra! hn
  have hh:D⊆(Q:Set ℂ):=by
    intro z hz
    by_contra h
    have H:z∈X Q:=⟨hz,h⟩
    simpa [hn] using H
  have hp:0<(volume:Measure ℂ) D:=measure_ball_pos volume 0 one_pos
  have hz:(volume:Measure ℂ) (Q:Set ℂ)=0:=Q.finite_toSet.measure_zero _
  have hm:=measure_mono (μ:=(volume:Measure ℂ)) hh
  rw [hz] at hm
  exact (not_le_of_gt hp) hm

theorem X_connected (Q:Finset ℂ):IsConnected (X Q):=
  ⟨X_nonempty Q,TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank
    (E:=ℂ) (by simp [Complex.rank_real_complex]) isOpen_ball (convex_ball 0 1).isPreconnected
    Q.finite_toSet.isClosed Q.finite_toSet.isDiscrete⟩

theorem P_nontrivial (Q:Finset ℂ):(P Q).Nontrivial:=by
  refine ⟨1,Or.inl ?_, -1,Or.inl ?_,by norm_num⟩ <;> simp [D]

theorem disk_univ:GeneralMultibrot.CanonicalHyperbolic.Univ D id where
  diff:=differentiableOn_id
  maps:=mapsTo_id _
  deriv_ne:=by intro z hz;simp
  lift:=by intro f hf hm a ha b hb hab;exact ⟨f,hf,hm,fun _ _=>rfl,hab.symm⟩

theorem lam_disk {z:ℂ}(hz:z∈D):lam D z=2/(1-‖z‖^2):=by
  change GeneralMultibrot.CanonicalHyperbolic.lam D z=_
  simpa using disk_univ.lam_mul isOpen_ball hz

theorem disk_facts {z:ℂ}(hz:z∈D):
    0<lam D z∧ContDiffAt ℝ 1 (W fun y=>Real.log (lam D y)) z∧
    DifferentiableAt ℝ (fun y=>Real.log (lam D y)) z∧
    fderiv ℝ (W fun y=>Real.log (lam D y)) z 1+
      I*fderiv ℝ (W fun y=>Real.log (lam D y)) z I=((lam D z^2:ℝ):ℂ):=
  lam_curv disk_univ isOpen_ball ⟨z,hz,rfl⟩

theorem punctured_disk_facts (Q:Finset ℂ){z:ℂ}(hz:z∈X Q):
    0<lam (X Q) z∧ContDiffAt ℝ 1 (W fun y=>Real.log (lam (X Q) y)) z∧
    DifferentiableAt ℝ (fun y=>Real.log (lam (X Q) y)) z∧
    fderiv ℝ (W fun y=>Real.log (lam (X Q) y)) z 1+
      I*fderiv ℝ (W fun y=>Real.log (lam (X Q) y)) z I=((lam (X Q) z^2:ℝ):ℂ):=by
  have hc:IsConnected (P Q)ᶜ:=X_eq Q ▸ X_connected Q
  have hm:z∉P Q:=by
    change z∈(P Q)ᶜ
    rwa [← X_eq]
  rw [X_eq]
  exact generic_lam_facts (P_closed Q) hc (P_nontrivial Q) hm

theorem u_nonneg (Q:Finset ℂ){z:ℂ}(hz:z∈X Q):0≤u Q z:=by
  have hD:=disk_facts hz.1
  have hM:=lam_anti (X_open Q) (show X Q⊆D from sdiff_subset) hz
  exact sub_nonneg.mpr (Real.log_le_log hD.1 hM)

theorem u_diff (Q:Finset ℂ){z:ℂ}(hz:z∈X Q):DifferentiableAt ℝ (u Q) z:=
  (punctured_disk_facts Q hz).2.2.1.sub (disk_facts hz.1).2.2.1

theorem W_u_local_eq (Q:Finset ℂ){z:ℂ}(hz:z∈X Q):
    W (u Q)=ᶠ[𝓝 z] fun y=>W (fun x=>Real.log (lam (X Q) x)) y-
        W (fun x=>Real.log (lam D x)) y:=by
  filter_upwards [(X_open Q).mem_nhds hz] with y hy
  exact W_sub (punctured_disk_facts Q hy).2.2.1 (disk_facts hy.1).2.2.1

theorem W_u_cd (Q:Finset ℂ){z:ℂ}(hz:z∈X Q):ContDiffAt ℝ 1 (W (u Q)) z:=
  ((punctured_disk_facts Q hz).2.1.sub (disk_facts hz.1).2.1).congr_of_eventuallyEq (W_u_local_eq Q hz)

theorem u_curvature (Q:Finset ℂ){z:ℂ}(hz:z∈X Q):
    fderiv ℝ (W (u Q)) z 1+I*fderiv ℝ (W (u Q)) z I=
      ((lam (X Q) z^2-lam D z^2:ℝ):ℂ):=by
  rw [(W_u_local_eq Q hz).fderiv_eq,
    fderiv_fun_sub ((punctured_disk_facts Q hz).2.1.differentiableAt one_ne_zero)
      ((disk_facts hz.1).2.1.differentiableAt one_ne_zero)]
  simp only [_root_.sub_apply]
  let A:=fderiv ℝ (W fun y=>Real.log (lam (X Q) y)) z
  let B:=fderiv ℝ (W fun y=>Real.log (lam D y)) z
  change A 1-B 1+I*(A I-B I)=_
  calc
    _=(A 1+I*A I)-(B 1+I*B I):=by ring
    _=((lam (X Q) z^2:ℝ):ℂ)-((lam D z^2:ℝ):ℂ):=by
      rw [show A 1+I*A I=((lam (X Q) z^2:ℝ):ℂ) from (punctured_disk_facts Q hz).2.2.2,
        show B 1+I*B I=((lam D z^2:ℝ):ℂ) from (disk_facts hz.1).2.2.2]
    _= _:=by exact (Complex.ofReal_sub _ _).symm

theorem u_cusp_gradient (Q:Finset ℂ){e:ℂ}(he:e∈Q)(hD:e∈D):
    Tendsto (fun z=>(z-e)*W (u Q) z) (𝓝[≠] e) (𝓝 (-1)):=by
  have hp:∀ᶠ z in 𝓝[≠] e,z∈(P Q)ᶜ:=by
    rw [← X_eq]
    rw [eventually_nhdsWithin_iff]
    filter_upwards [isOpen_ball.mem_nhds hD,
      (Q.finite_toSet.sdiff (t:={e})).isClosed.isOpen_compl.mem_nhds
        (show e∉(Q:Set ℂ)\{e} by simp)] with z hzD hzQ hne
    exact ⟨hzD,fun h=>hzQ ⟨h,hne⟩⟩
  have hc:IsConnected (P Q)ᶜ:=X_eq Q ▸ X_connected Q
  have hg:=generic_tendsto_puncture (P_closed Q) hc (P_nontrivial Q) (Or.inr he) hp
  change Tendsto (fun z=>(z-e)*W (fun x=>Real.log (lam (P Q)ᶜ x)) z) (𝓝[≠] e) (𝓝 (-1)) at hg
  rw [← X_eq] at hg
  have hDgrad:Tendsto (fun z=>(z-e)*W (fun x=>Real.log (lam D x)) z) (𝓝[≠] e) (𝓝 0):=by
    have H:ContinuousAt (fun z:ℂ=>(z-e)*W (fun x=>Real.log (lam D x)) z) e:=
      (continuous_id.continuousAt.sub continuous_const.continuousAt).mul (disk_facts hD).2.1.continuousAt
    simpa using H.tendsto.mono_left (nhdsWithin_le_nhds (s:=({e}:Set ℂ)ᶜ))
  have hlim:=hg.sub hDgrad
  simp only [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hp] with z hz
  rw [← X_eq] at hz
  have hw:W (u Q) z=W (fun x=>Real.log (lam (X Q) x)) z-W (fun x=>Real.log (lam D x)) z:=
    (W_u_local_eq Q hz).self_of_nhds
  rw [hw]
  ring

end GeneralMultibrot.ActualDiskPunctureCurvature
