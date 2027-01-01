/- A genuine degree-d analytic disk power on the recovered original
return, without assuming original bounded critical orbit or connected
filled set. The Riemann coordinates and complete d-root fibers are
derived on the physical source. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoRecoveredDomain
public import GeneralMultibrot.ActualPrimitiveAdmissiblePowerFiber
public import GeneralMultibrot.ProperDiskPower
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.RiemannMapping.Normalization
public import GeneralMultibrot.TauCeti.Analysis.Complex.Conformal.Inverse.Function
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.ActualPrimitiveNearClassPseudoDynamics
open GeneralMultibrot.ActualPrimitiveAdmissiblePowerFiber GeneralMultibrot.ActualPrimitiveAdmissibleSourceDisk
open GeneralMultibrot.ActualPrimitivePseudoRecoveredDomain
open GeneralMultibrot.ProperDiskPower GeneralMultibrot.PowerCovering
namespace GeneralMultibrot.ActualPrimitiveRecoveryDiskPower
set_option maxHeartbeats 3200000

structure RecoveryDisk (U : Set ℂ) (z : ℂ) where
  ψ : ℂ→ℂ
  φ : ℂ→ℂ
  ψd : DifferentiableOn ℂ ψ U
  φd : DifferentiableOn ℂ φ (ball 0 1)
  ψb : BijOn ψ U (ball 0 1)
  φb : BijOn φ (ball 0 1) U
  left : ∀ x∈U,φ (ψ x)=x
  right : ∀ w∈ball (0:ℂ) 1,ψ (φ w)=w
  ψ0 : ψ z=0
  φ0 : φ 0=z

theorem actual_recovery_disk {U : Set ℂ} {z : ℂ}
    (hUo : IsOpen U) (hUs : IsSimplyConnected U) (hUb : Bornology.IsBounded U)
    (hz : z∈U) : Nonempty (RecoveryDisk U z) := by
  have hUproper : U≠univ := fun he=>NormedSpace.unbounded_univ ℝ ℂ (he ▸ hUb)
  obtain ⟨ψ,hψ⟩ := TauCeti.exists_isNormalizedRiemannMapOn hUo hUs hUproper hz
  let φ := Function.invFunOn ψ U
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := by
    have h := DifferentiableOn.invFunOn hψ.differentiableOn hUo hψ.injOn
    rwa [hψ.image_eq] at h
  have hφb : BijOn φ (ball 0 1) U := hψ.bijOn.symm hψ.bijOn.invOn_invFunOn.symm
  have hφ0 : φ 0=z := hψ.injOn (hφb.mapsTo (mem_ball_self one_pos)) hz
    (by rw [hψ.map_base]; exact hψ.bijOn.surjOn.rightInvOn_invFunOn (mem_ball_self one_pos))
  exact ⟨⟨ψ,φ,hψ.differentiableOn,hφd,hψ.bijOn,hφb,
    hψ.injOn.leftInvOn_invFunOn,hψ.bijOn.surjOn.rightInvOn_invFunOn,hψ.map_base,hφ0⟩⟩

/-- The full critical source contains every d-th-power partner. -/
theorem actual_admissible_source_complete_power {d p:ℕ}(hd:2≤d)(hp:0<p){c:ℂ}
    (D:AdmissibleSource d p c)(hE:D.E=connectedComponentIn (((criticalIter d c)^[p])⁻¹'D.V) 0)
    {x y:ℂ}(hx:x∈D.E)(he:y^d=x^d):y∈D.E:=by
  let f:=criticalIter d c
  by_cases hx0:x=0
  · have hy0:y=0:=by
      by_contra h
      exact pow_ne_zero _ h (by simpa [hx0,zero_pow (show d≠0 by omega)] using he)
    rw[hy0];exact D.zero
  let ζ:=y/x
  have hζ:ζ^d=1:=by dsimp[ζ];rw[div_pow,he,div_self (pow_ne_zero _ hx0)]
  have hEq:∀u:ℂ,(f^[p]) (ζ*u)=(f^[p]) u:=by
    intro u
    have hF:f (ζ*u)=f u:=by change (ζ*u)^d+c=u^d+c;rw[mul_pow,hζ,one_mul]
    obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hp.ne'
    simpa only[iterate_succ_apply] using congrArg (f^[n]) hF
  let A:=(fun u:ℂ=>ζ*u) '' D.E
  have h0:(0:ℂ)∈A:=⟨0,D.zero,by simp⟩
  have hA: IsPreconnected A:=(hE.symm▸isPreconnected_connectedComponentIn).image _
    (by fun_prop)
  have hMap:A⊆(f^[p])⁻¹'D.V:=by
    rintro _ ⟨u,hu,rfl⟩
    change f^[p] (ζ*u)∈D.V
    rw[hEq];exact D.ret hu
  have hSub:=hA.subset_connectedComponentIn h0 hMap
  rw[←hE] at hSub
  apply hSub
  exact ⟨x,hx,by dsimp[ζ];field_simp⟩

/-- Exact recovered analytic return normal form, d identified by
literal all-root fibers. The parameter need not belong to M. -/
theorem actual_recovered_disk_power {d p:ℕ}(hd:2≤d)(hp:0<p){c:ℂ}
    (A:AdmissibleSource d p c)(hE:A.E=connectedComponentIn (((criticalIter d c)^[p])⁻¹'A.V) 0)
    (hVo:IsPreconnected A.V)(hVb:IsBounded A.V)(hVf:IsPreconnected A.Vᶜ)
    (hC:IsCompact (closure A.E))(hFr:∀z∈frontier A.E,(criticalIter d c)^[p] z∉A.V):
    ∃C₁:RecoveryDisk A.E 0,∃C₂:RecoveryDisk A.V ((criticalIter d c)^[p] 0),
      ∃ω:ℂ,‖ω‖=1∧∀z∈ball (0:ℂ) 1,
        C₂.ψ ((criticalIter d c)^[p] (C₁.φ z))=ω*z^d:=by
  let F:ℂ→ℂ:=(criticalIter d c)^[p]
  let D:=ball (0:ℂ) 1
  have h0V:F 0∈A.V:=A.ret A.zero
  obtain ⟨hEb,hEf,hEs,-⟩:=actual_admissible_source_disk hd A hE hVb hVf
  have hVne:A.V.Nonempty:=⟨F 0,h0V⟩
  have hVHull:TauCeti.filledHull A.V=A.V:=TauCeti.filledHull_eq_self hVf
    (fun hb=>NormedSpace.unbounded_univ ℝ ℂ (by simpa using hVb.union hb))
  have hVs:IsSimplyConnected A.V:=TauCeti.isSimplyConnected_of_filledHull_subset A.openV
    ⟨hVne,hVo⟩ hVHull.le
  obtain ⟨C₁⟩:=actual_recovery_disk A.openE hEs hEb A.zero
  obtain ⟨C₂⟩:=actual_recovery_disk A.openV hVs hVb h0V
  let g:ℂ→ℂ:=fun z=>C₂.ψ (F (C₁.φ z))
  have hf:Differentiable ℂ (criticalIter d c):=by unfold criticalIter;fun_prop
  have hF:Differentiable ℂ F:=hf.iterate p
  have hgD:DifferentiableOn ℂ g D:=
    C₂.ψd.comp (hF.differentiableOn.comp C₁.φd (mapsTo_univ _ _))
      (fun z hz=>A.ret (C₁.φb.mapsTo hz))
  have hgM:MapsTo g D D:=fun z hz=>C₂.ψb.mapsTo (A.ret (C₁.φb.mapsTo hz))
  have hg0:g 0=0:=by dsimp[g];rw[C₁.φ0,C₂.ψ0]
  have hUni:=actual_return_power_fiber hd hp A hE hVb hVf
  have hUnique:∀z∈D,g z=0→z=0:=by
    intro z hz hzg
    have he:F (C₁.φ z)=F 0:=C₂.ψb.injOn (A.ret (C₁.φb.mapsTo hz)) h0V
      (hzg.trans C₂.ψ0.symm)
    have hPow:=hUni _ (C₁.φb.mapsTo hz) 0 A.zero he
    have hz':C₁.φ z=0:=by
      by_contra h
      exact pow_ne_zero _ h (by simpa [zero_pow (show d≠0 by omega)] using hPow)
    rw[←C₁.right z hz,hz',C₁.ψ0]
  have hProper:∀ t∈Ioo (0:ℝ) 1, IsCompact (D∩g⁻¹'closedBall 0 t):=by
    intro t ht
    let K:=C₂.φ '' closedBall 0 t
    have hK:IsCompact K:=(isCompact_closedBall _ _).image_of_continuousOn
      (C₂.φd.continuousOn.mono (closedBall_subset_ball ht.2))
    have hKV:K⊆A.V:=by
      rintro _ ⟨z,hz,rfl⟩
      exact C₂.φb.mapsTo (closedBall_subset_ball ht.2 hz)
    let T:=A.E∩F⁻¹'K
    have hT:IsCompact T:=actual_recovered_domain_proper hF.continuous A.openE hC hFr hK hKV
    have he:C₁.ψ ''T=D∩g⁻¹'closedBall 0 t:=by
      ext z
      constructor
      · rintro ⟨w,hw,rfl⟩
        refine ⟨C₁.ψb.mapsTo hw.1,?_⟩
        obtain ⟨u,hu,he⟩:=hw.2
        change C₂.ψ (F (C₁.φ (C₁.ψ w)))∈closedBall 0 t
        rw[C₁.left w hw.1,←he,C₂.right u (closedBall_subset_ball ht.2 hu)]
        exact hu
      · rintro ⟨hz,hzg⟩
        refine ⟨C₁.φ z,⟨C₁.φb.mapsTo hz,?_⟩,C₁.right z hz⟩
        refine ⟨g z,hzg,?_⟩
        exact C₂.left _ (A.ret (C₁.φb.mapsTo hz))
    rw[←he]
    exact hT.image_of_continuousOn (C₁.ψd.continuousOn.mono inter_subset_left)
  obtain ⟨k,hk,ω,hω,hPower⟩:=proper_disk_single_zero_power hgD hgM hg0 hUnique hProper
  let u:ℂ:=1/2
  have huD:u∈D:=by dsimp[D,u];norm_num[mem_ball_zero_iff,norm_div]
  have hu0:u≠0:=by norm_num[u]
  let x:=C₁.φ u
  have hx:x∈A.E:=C₁.φb.mapsTo huD
  have hx0:x≠0:=by
    intro he
    apply hu0
    rw[←C₁.right u huD,show C₁.φ u=0 from he,C₁.ψ0]
  let y:=F x
  have hyV:y∈A.V:=A.ret hx
  let w:=g u
  have hwD:w∈D:=hgM huD
  have hw0:w≠0:=fun he=>hu0 (hUnique u huD he)
  have hW:w=C₂.ψ y:=rfl
  let S:={z:ℂ // z∈D∧g z=w}
  let T:={z:ℂ // z∈A.E∧F z=y}
  have hMaps(z:S):F (C₁.φ z)=y:=by
    apply C₂.ψb.injOn (A.ret (C₁.φb.mapsTo z.2.1)) hyV
    exact z.2.2
  let m:S→T:=fun z=>⟨C₁.φ z,⟨C₁.φb.mapsTo z.2.1,hMaps z⟩⟩
  have hmI:Injective m:=fun z z' he=>Subtype.ext
    (C₁.φb.injOn z.2.1 z'.2.1 (congrArg Subtype.val he))
  have hmS:Surjective m:=by
    intro z
    have hzD:C₁.ψ z∈D:=C₁.ψb.mapsTo z.2.1
    have hzG:g (C₁.ψ z)=w:=by
      change C₂.ψ (F (C₁.φ (C₁.ψ z)))=w
      rw[C₁.left z z.2.1,z.2.2]
    refine ⟨⟨C₁.ψ z,⟨hzD,hzG⟩⟩,Subtype.ext ?_⟩
    exact C₁.left z z.2.1
  have hST:Nat.card S=Nat.card T:=Nat.card_congr (Equiv.ofBijective m ⟨hmI,hmS⟩)
  have hT:∀z:ℂ,(z∈A.E∧F z=y)↔z^d=x^d:=by
    intro z;constructor
    · rintro ⟨hz,hzY⟩;exact hUni _ hz _ hx hzY
    · intro hz
      have hzE:=actual_admissible_source_complete_power hd hp A hE hx hz
      refine ⟨hzE,?_⟩
      obtain ⟨n,hpEq⟩:=Nat.exists_eq_succ_of_ne_zero hp.ne'
      change (criticalIter d c)^[p] z=(criticalIter d c)^[p] x
      rw[hpEq,iterate_succ_apply,iterate_succ_apply]
      apply congrArg _
      change z^d+c=x^d+c
      rw[hz]
  have hTc:Nat.card T=d:=(Nat.card_congr (Equiv.subtypeEquivRight hT)).trans
    (powerFiber_natCard d (by omega) (x^d) (pow_ne_zero _ hx0))
  have hω0:ω≠0:=norm_ne_zero_iff.mp (by rw[hω];exact one_ne_zero)
  have hEq(z:ℂ):(z∈D∧g z=w)↔z^k=w/ω:=by
    constructor
    · rintro ⟨hz,he⟩
      have hh:=hPower hz
      rw[he] at hh
      exact (eq_div_iff hω0).mpr (by rw[mul_comm];exact hh.symm)
    · intro he
      have hnorm:‖z‖^k=‖w‖:=by rw[←norm_pow,he,norm_div,hω,div_one]
      have hz:z∈D:=by
        rw[mem_ball_zero_iff]
        by_contra! hh
        have hw1:‖w‖<1:=mem_ball_zero_iff.mp hwD
        linarith[one_le_pow₀ hh (n:=k)]
      refine ⟨hz,?_⟩
      rw[hPower hz]
      change ω*z^k=w
      rw[he,mul_comm,div_mul_cancel₀ _ hω0]
  have hSc:Nat.card S=k:=(Nat.card_congr (Equiv.subtypeEquivRight hEq)).trans
    (powerFiber_natCard k hk (w/ω) (div_ne_zero hw0 hω0))
  have he:k=d:=hSc.symm.trans (hST.trans hTc)
  exact ⟨C₁,C₂,ω,hω,fun z hz=>(hPower hz).trans (congrArg (fun m:ℕ=>ω*z^m) he)⟩

end GeneralMultibrot.ActualPrimitiveRecoveryDiskPower
