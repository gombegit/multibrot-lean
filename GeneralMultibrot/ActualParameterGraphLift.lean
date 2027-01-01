/- Genuine holomorphic d-sheet preimage marking on one physical
simply connected parameter domain. The actual complete preimage is
transported bijectively, and the previously marked subset retained
when its motion is dynamically equivariant. -/
module
public import GeneralMultibrot.PrecriticalFreeProfiles
public import GeneralMultibrot.ActualMarkedMotionFamily
public import GeneralMultibrot.ActualReturnDiskNormalForm
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot
open GeneralMultibrot.PrecriticalFreeProfiles GeneralMultibrot.PowerCovering GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualMarkedMotionFamily GeneralMultibrot.ActualReturnDiskNormalForm GeneralMultibrot.Slod
namespace GeneralMultibrot.ActualParameterGraphLift
set_option maxHeartbeats 1800000

structure MovingMarks (U:Set ℂ)(a:ℂ)(S:ℂ→Set ℂ) where
  g : ℂ → ℂ → ℂ
  holo : ∀z∈S a,DifferentiableOn ℂ (g z) U
  base : ∀z∈S a,g z a=z
  bij : ∀c∈U,BijOn (fun z=>g z c) (S a) (S c)

def preimageMarks (d:ℕ)(S:ℂ→Set ℂ)(c:ℂ):Set ℂ:=criticalIter d c ⁻¹' S c

theorem actual_lift_moving_marks {d:ℕ}(hd:2≤d){U:Set ℂ}(hUo:IsOpen U)(hUs:IsSimplyConnected U)
    {a:ℂ}(ha:a∈U){S:ℂ→Set ℂ}(M:MovingMarks U a S)
    (hAvoid:∀c∈U,c∉S c):
    ∃N:MovingMarks U a (preimageMarks d S),
      (∀z∈preimageMarks d S a,∀c∈U,criticalIter d c (N.g z c)=M.g (criticalIter d a z) c)∧
      (∀(hF:∀c∈U,MapsTo (criticalIter d c) (S c) (S c))
        (hComm:∀z∈S a,∀c∈U,criticalIter d c (M.g z c)=M.g (criticalIter d a z) c),
        (∀z∈S a,∀c∈U,N.g z c=M.g z c)∧
        ∀z∈preimageMarks d S a,∀c∈U,criticalIter d c (N.g z c)=N.g (criticalIter d a z) c):=by
  classical
  have hd0:0<d:=by omega
  have hUc:IsPreconnected U:=hUs.isPathConnected.isConnected.isPreconnected
  let S':ℂ→Set ℂ:=preimageMarks d S
  have hRoot(z:ℂ)(hz:z∈S' a):∃g:ℂ→ℂ,DifferentiableOn ℂ g U∧
      (∀c∈U,g c^d=M.g (criticalIter d a z) c-c)∧g a=z:=by
    have hS:criticalIter d a z∈S a:=hz
    have hD:DifferentiableOn ℂ (fun c=>M.g (criticalIter d a z) c-c) U:=
      (M.holo _ hS).sub differentiableOn_id
    have hNe:∀c∈U,M.g (criticalIter d a z) c-c≠0:=by
      intro c hc he
      have hMem:M.g (criticalIter d a z) c∈S c:=(M.bij c hc).mapsTo hS
      rw [sub_eq_zero.1 he] at hMem
      exact hAvoid c hc hMem
    apply exists_holomorphic_root_normalized hd0 hUo hUs hD hNe ha
    rw [M.base _ hS,criticalIter,add_sub_cancel_right]
  choose! g hgd hgp hg0 using hRoot
  have hMap(z:ℂ)(hz:z∈S' a)(c:ℂ)(hc:c∈U):
      criticalIter d c (g z c)=M.g (criticalIter d a z) c:=by
    rw [criticalIter,hgp z hz c hc,sub_add_cancel]
  have hNonzero(z:ℂ)(hz:z∈S' a)(c:ℂ)(hc:c∈U):g z c≠0:=by
    intro he
    have h:=hMap z hz c hc
    rw [he,criticalIter,zero_pow hd0.ne',zero_add] at h
    have hMem:M.g (criticalIter d a z) c∈S c:=(M.bij c hc).mapsTo hz
    rw [←h] at hMem
    exact hAvoid c hc hMem
  have hBij(c:ℂ)(hc:c∈U):BijOn (fun z=>g z c) (S' a) (S' c):=by
    refine ⟨?_,?_,?_⟩
    · intro z hz
      change criticalIter d c (g z c)∈S c
      rw [hMap z hz c hc]
      exact (M.bij c hc).mapsTo hz
    · intro z hz z' hz' he
      change g z c=g z' c at he
      have hEq:criticalIter d a z=criticalIter d a z':=(M.bij c hc).injOn hz hz' (by
        rw [←hMap z hz c hc,←hMap z' hz' c hc,he])
      have hPow:∀w∈U,g z w^d=g z' w^d:=by
        intro w hw
        rw [hgp z hz w hw,hgp z' hz' w hw,hEq]
      have hRootEq:=eq_of_npow_eq hd0 hUc (hgd z hz).continuousOn (hgd z' hz').continuousOn hPow
        (hNonzero z' hz') hc he ha
      rwa [hg0 z hz,hg0 z' hz'] at hRootEq
    · intro w hw
      obtain ⟨y,hy,hyE⟩:=(M.bij c hc).surjOn hw
      change M.g y c=criticalIter d c w at hyE
      obtain ⟨z₀,hz₀⟩:=criticalIter_surjective d hd0 a y
      have hzS:z₀∈S' a:=by change criticalIter d a z₀∈S a;rw [hz₀];exact hy
      have he:criticalIter d c (g z₀ c)=criticalIter d c w:=by
        rw [hMap z₀ hzS c hc,hz₀,hyE]
      have heP:(g z₀ c)^d=w^d:=by
        rw [criticalIter,criticalIter] at he
        exact add_right_cancel he
      let ζ:=w/g z₀ c
      have hζ:ζ^d=1:=by
        dsimp [ζ]
        rw [div_pow,←heP,div_self (pow_ne_zero _ (hNonzero z₀ hzS c hc))]
      let z:=ζ*z₀
      have hzEq:criticalIter d a z=y:=by
        dsimp [z]
        rw [criticalIter,mul_pow,hζ,one_mul,←criticalIter,hz₀]
      have hz:z∈S' a:=by change criticalIter d a z∈S a;rw [hzEq];exact hy
      have hPow:∀v∈U,(ζ*g z₀ v)^d=(g z v)^d:=by
        intro v hv
        rw [mul_pow,hζ,one_mul,hgp z₀ hzS v hv,hgp z hz v hv,hzEq,hz₀]
      have hAgree:=eq_of_npow_eq hd0 hUc ((hgd z₀ hzS).const_mul ζ).continuousOn (hgd z hz).continuousOn
        hPow (hNonzero z hz) ha (by rw [hg0 z₀ hzS,hg0 z hz]) hc
      refine ⟨z,hz,?_⟩
      change g z c=w
      change ζ*g z₀ c=g z c at hAgree
      rw [←hAgree]
      exact div_mul_cancel₀ _ (hNonzero z₀ hzS c hc)
  let N:MovingMarks U a S':=⟨g,hgd,hg0,hBij⟩
  refine ⟨N,hMap,?_⟩
  intro hF hComm
  have hAgree:∀z∈S a,∀c∈U,N.g z c=M.g z c:=by
    intro z hz c hc
    have hz':z∈S' a:=hF a ha hz
    have hPow:∀v∈U,g z v^d=M.g z v^d:=by
      intro v hv
      have he:=hComm z hz v hv
      rw [criticalIter] at he
      rw [hgp z hz' v hv,←he,add_sub_cancel_right]
    have hNe:∀v∈U,M.g z v≠0:=by
      intro v hv he
      have he':criticalIter d v (M.g z v)=M.g (criticalIter d a z) v:=hComm z hz v hv
      rw [he,criticalIter,zero_pow hd0.ne',zero_add] at he'
      have hMem:M.g (criticalIter d a z) v∈S v:=(M.bij v hv).mapsTo (hF a ha hz)
      rw [←he'] at hMem
      exact hAvoid v hv hMem
    exact eq_of_npow_eq hd0 hUc (hgd z hz').continuousOn (M.holo z hz).continuousOn
      hPow hNe ha ((hg0 z hz').trans (M.base z hz).symm) hc
  refine ⟨hAgree,?_⟩
  intro z hz c hc
  exact (hMap z hz c hc).trans (hAgree (criticalIter d a z) hz c hc).symm

theorem actual_moving_marks_plane_motion {U:Set ℂ}{a:ℂ}{S:ℂ→Set ℂ}
    (D:DiskCoordinates U a)(M:MovingMarks U a S):
    ∃N:Motion,(∀z∈S a,∀c∈U,N.H (D.ψ c) z=M.g z c)∧
      ∀c∈U,N.H (D.ψ c) '' S a=S c:=by
  let T:Set (ℂ→ℂ):=(fun z=>M.g z∘D.φ) '' S a
  have hD:∀f∈T,DifferentiableOn ℂ f (ball 0 1):=by
    rintro _ ⟨z,hz,rfl⟩
    exact (M.holo z hz).comp D.φd D.φb.mapsTo
  have hI:∀f∈T,∀g∈T,∀s∈ball (0:ℂ) 1,f s=g s→f=g:=by
    rintro _ ⟨z,hz,rfl⟩ _ ⟨z',hz',rfl⟩ s hs he
    have hEq: z=z':=(M.bij _ (D.φb.mapsTo hs)).injOn hz hz' he
    rw [hEq]
  obtain ⟨N,hN⟩:=motion_of_marked_functions hD hI
  have hPres(z:ℂ)(hz:z∈S a)(c:ℂ)(hc:c∈U):N.H (D.ψ c) z=M.g z c:=by
    have h:=hN _ (mem_image_of_mem _ hz) (D.ψ c) (D.ψb.mapsTo hc)
    simpa only [Function.comp_apply,D.φ0,M.base z hz,D.left c hc] using h
  refine ⟨N,hPres,?_⟩
  intro c hc
  have hEq:EqOn (N.H (D.ψ c)) (fun z=>M.g z c) (S a):=fun z hz=>hPres z hz c hc
  rw [hEq.image_eq,(M.bij c hc).image_eq]

end GeneralMultibrot.ActualParameterGraphLift
