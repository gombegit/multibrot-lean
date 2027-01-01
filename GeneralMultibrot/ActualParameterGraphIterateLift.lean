/- Actual simultaneous preimage marking, preserving every earlier
depth and polynomial equivariance. The only avoidance premise is
that the true critical value does not meet the actual earlier cuts;
it is supplied geometrically in the parameter application. -/
module
public import GeneralMultibrot.ActualParameterGraphLift
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.ActualParameterGraphLift GeneralMultibrot.ActualReturnDiskNormalForm
open GeneralMultibrot.Slod
namespace GeneralMultibrot.ActualParameterGraphIterateLift
set_option maxHeartbeats 1700000

def iteratedMarks (d:ℕ)(S:ℂ→Set ℂ):ℕ→ℂ→Set ℂ
  | 0=>S
  | k+1=>preimageMarks d (iteratedMarks d S k)

theorem iteratedMarks_eq_preimage (d:ℕ)(S:ℂ→Set ℂ)(c:ℂ)(n:ℕ):
    iteratedMarks d S n c=((criticalIter d c)^[n]) ⁻¹' S c:=by
  induction n with
  |zero=>simp [iteratedMarks]
  |succ n ih=>simp only [iteratedMarks,preimageMarks,ih,iterate_succ,preimage_comp]

theorem iteratedMarks_forward {d:ℕ}{S:ℂ→Set ℂ}{c:ℂ}
    (hF:MapsTo (criticalIter d c) (S c) (S c))(n:ℕ):
    MapsTo (criticalIter d c) (iteratedMarks d S n c) (iteratedMarks d S n c):=by
  induction n with
  |zero=>exact hF
  |succ n ih=>exact fun z hz=>ih hz

theorem iteratedMarks_mono {d:ℕ}{S:ℂ→Set ℂ}{c:ℂ}
    (hF:MapsTo (criticalIter d c) (S c) (S c)):
    Monotone (fun n:ℕ=>iteratedMarks d S n c):=by
  apply monotone_nat_of_le_succ
  intro n z hz
  exact iteratedMarks_forward hF n hz

theorem actual_iterated_moving_marks {d:ℕ}(hd:2≤d){U:Set ℂ}(hUo:IsOpen U)(hUs:IsSimplyConnected U)
    {a:ℂ}(ha:a∈U){S:ℂ→Set ℂ}(M:MovingMarks U a S)
    (hF:∀c∈U,MapsTo (criticalIter d c) (S c) (S c))
    (hComm:∀z∈S a,∀c∈U,criticalIter d c (M.g z c)=M.g (criticalIter d a z) c)
    (n:ℕ)(hAvoid:∀ j<n,∀c∈U,c∉iteratedMarks d S j c):
    ∃N:MovingMarks U a (iteratedMarks d S n),
      (∀j≤n,∀c∈U,BijOn (fun z=>N.g z c) (iteratedMarks d S j a) (iteratedMarks d S j c))∧
      (∀z∈S a,∀c∈U,N.g z c=M.g z c)∧
      ∀z∈iteratedMarks d S n a,∀c∈U,criticalIter d c (N.g z c)=N.g (criticalIter d a z) c:=by
  induction n with
  |zero=>
    refine ⟨M,?_,fun _ _ _ _=>rfl,hComm⟩
    intro j hj c hc
    have he:j=0:=by omega
    subst j
    exact M.bij c hc
  |succ n ih=>
    obtain ⟨N,hNdepth,hNbase,hNcomm⟩:=ih (fun j hj c hc=>hAvoid j (by omega) c hc)
    obtain ⟨P,hMap,hRet⟩:=actual_lift_moving_marks hd hUo hUs ha N (hAvoid n (by omega))
    have hNth:∀c∈U,MapsTo (criticalIter d c) (iteratedMarks d S n c) (iteratedMarks d S n c):=
      fun c hc=>iteratedMarks_forward (hF c hc) n
    obtain ⟨hAgree,hPcomm⟩:=hRet hNth hNcomm
    refine ⟨P,?_,?_,hPcomm⟩
    · intro j hj c hc
      by_cases h:j=n+1
      · subst j
        exact P.bij c hc
      · have hjn:j≤n:=by omega
        have hEq:EqOn (fun z=>P.g z c) (fun z=>N.g z c) (iteratedMarks d S j a):=
          fun z hz=>hAgree z (iteratedMarks_mono (hF a ha) hjn hz) c hc
        exact (hNdepth j hjn c hc).congr hEq.symm
    · intro z hz c hc
      exact (hAgree z (iteratedMarks_mono (hF a ha) (Nat.zero_le n) hz) c hc).trans (hNbase z hz c hc)

theorem actual_iterated_moving_marks_plane_motion {d:ℕ}(hd:2≤d){U:Set ℂ}(hUo:IsOpen U)(hUs:IsSimplyConnected U)
    {a:ℂ}(ha:a∈U){S:ℂ→Set ℂ}(D:DiskCoordinates U a)(M:MovingMarks U a S)
    (hF:∀c∈U,MapsTo (criticalIter d c) (S c) (S c))
    (hComm:∀z∈S a,∀c∈U,criticalIter d c (M.g z c)=M.g (criticalIter d a z) c)
    (n:ℕ)(hAvoid:∀ j<n,∀c∈U,c∉iteratedMarks d S j c):
    ∃N:Motion,
      (∀j≤n,∀c∈U,N.H (D.ψ c) '' iteratedMarks d S j a=iteratedMarks d S j c)∧
      (∀z∈S a,∀c∈U,N.H (D.ψ c) z=M.g z c)∧
      ∀z∈iteratedMarks d S n a,∀c∈U,criticalIter d c (N.H (D.ψ c) z)=N.H (D.ψ c) (criticalIter d a z):=by
  obtain ⟨P,hPdepth,hPbase,hPcomm⟩:=actual_iterated_moving_marks hd hUo hUs ha M hF hComm n hAvoid
  obtain ⟨N,hN,_⟩:=actual_moving_marks_plane_motion D P
  refine ⟨N,?_,?_,?_⟩
  · intro j hj c hc
    have hEq:EqOn (N.H (D.ψ c)) (fun z=>P.g z c) (iteratedMarks d S j a):=
      fun z hz=>hN z (iteratedMarks_mono (hF a ha) hj hz) c hc
    rw [hEq.image_eq,(hPdepth j hj c hc).image_eq]
  · intro z hz c hc
    exact (hN z (iteratedMarks_mono (hF a ha) (Nat.zero_le n) hz) c hc).trans (hPbase z hz c hc)
  · intro z hz c hc
    rw [hN z hz c hc,hN _ (iteratedMarks_forward (hF a ha) n hz) c hc]
    exact hPcomm z hz c hc

end GeneralMultibrot.ActualParameterGraphIterateLift
