/-
Exact reflected ordinary degree of a complete physical inverse
petal at a genuine regular marked boundary point. The degree is
the cardinality of the selected compact island fiber, and hence
can be bounded by the reduced model return through its true
hybrid conjugacy. No full-iterate degree is substituted.
-/
module
public import GeneralMultibrot.ActualDLInverseCollars
public import GeneralMultibrot.ActualDLCriticalOrdinaryCover
public import GeneralMultibrot.ActualFinePeripheralMarkDegree
public import GeneralMultibrot.PrimitivePhysicalLocalDegreeWidth
public import GeneralMultibrot.ActualSelectedDiskCapture
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function Bornology
open GeneralMultibrot.ActualDLInverseCollars GeneralMultibrot.ActualDLCriticalOrdinaryCover
open GeneralMultibrot.ActualFinePeripheralMarkDegree GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.LittleCycleDynamics GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.PrimitivePeripheralWidth
open GeneralMultibrot.ActualFilledFineCover GeneralMultibrot.ActualSelectedDiskCapture
namespace GeneralMultibrot.ActualDLInverseOrdinaryDegree
set_option maxHeartbeats 1800000

/-- The actual ordinary map of one full inverse petal, with exact
finite local degree at an arbitrary true regular target contact. -/
theorem actual_inverse_collar_ordinary_degree {d t:ℕ}(hd:2≤d)(c:ℂ)
    {K L X₀ Y₀:Set ℂ}(C:InverseCollar d t c K L X₀ Y₀)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)(hKn:K.Nontrivial)
    (hL:IsCompact L)(hLc:IsPreconnected L)(hLf:IsPreconnected Lᶜ)(hLn:L.Nontrivial)
    {w:ℂ}(hwL:w∈L)(hwReg:w∉criticalValueSet d c t)(hwCl:w∈closure (C.V\L)):
    let F:=(criticalIter d c)^[t]
    let e:ℕ:={z:ℂ|z∈K∧F z=w}.ncard
    0<e∧∃φ θ φ' θ' P Q T R:ℂ→ℂ,∃h k:ℝ,
      ExteriorPair K φ θ∧ExteriorPair L φ' θ'∧
      ∃ A:UniversalEnd (C.U\K) (𝓝ˢ K) θ P h,
      ∃ B:UniversalEnd (C.V\L) (𝓝ˢ L) θ' Q k,
      ∃ A₀:ReflectedOrdinaryEnd θ P h,∃ B₀:ReflectedOrdinaryEnd θ' Q k,
      ∃b:ℝ→ℝ,Continuous b∧StrictMono b∧(∀x,b (x+1)=b x+(e:ℝ))∧
      DifferentiableOn ℂ T (S h)∧DifferentiableOn ℂ R (S k)∧
      MapsTo T (S h) (S k)∧MapsTo R (S k) (S h)∧
      (∀z∈S h,Q (T z)=F (P z))∧(∀z∈S k,F (P (R z))=Q z)∧
      (∀z∈S h,R (T z)=z)∧(∀z∈S k,T (R z)=z)∧
      (∀z∈S h,T (z+1)=T z+(e:ℂ))∧
      (∀x:ℝ,Tendsto T (𝓝[S h] (x:ℂ)) (𝓝 (b x:ℂ))):=by
  let F:=(criticalIter d c)^[t]
  let e:ℕ:={z:ℂ|z∈K∧F z=w}.ncard
  let X:=C.U\K
  let Y:=C.V\L
  let Z:=criticalValueSet d c t
  let W:=C.V\Z
  let D:=C.U∩F⁻¹'W
  have hZF:Z.Finite:=(finite_Icc (1:ℕ) t).image (criticalOrbit d c)
  have hW:IsOpen W:=C.openV.sdiff hZF.isClosed
  have hX:IsOpen X:=C.openU.sdiff hK.isClosed
  have hY:IsOpen Y:=C.openV.sdiff hL.isClosed
  have hD:IsOpen D:=C.openU.inter (hW.preimage (return_continuous d c t))
  have hFd:Differentiable ℂ F:=iterate_holo d c t
  have hXder:∀z∈X,deriv F z≠0:=by
    intro z hz
    have hFz:F z∈Y:=⟨C.maps hz.1,fun h=>hz.2 (C.exactK.symm ▸ (show z∈C.U∩F⁻¹'L from ⟨hz.1,h⟩))⟩
    exact iterate_deriv_ne_zero hd c t (C.regularV hFz)
  have hDder:∀z∈D,deriv F z≠0:=fun z hz=>iterate_deriv_ne_zero hd c t hz.2.2
  have hMapK:MapsTo F K L:=fun z hz=>(show z∈C.U∩F⁻¹'L from C.exactK ▸ hz).2
  obtain ⟨M,hMproper,hMCov⟩:=C.actual_complement_cover hd hL
  obtain ⟨φ,θ,E⟩:=exterior_pair_exists hK hKc hKf hKn
  obtain ⟨φ',θ',E'⟩:=exterior_pair_exists hL hLc hLf hLn
  obtain ⟨P,h,A,hPF⟩:=actual_complete_one_hole_end E C.openU C.simplyU C.boundedU hK hKc hKf hKn C.containsK
  obtain ⟨Q,k,B,hQF⟩:=actual_complete_one_hole_end E' C.openV C.simplyV C.boundedV hL hLc hLf hLn C.containsL
  obtain ⟨T,R,n,hn,Td,Rd,Tm,Rm,Te,Re,RT,TR,Tp,Tlow⟩:=
    actual_cover_low_peripheral_equiv A.af B hX hFd.differentiableOn hXder M hMCov
      (actual_physical_cover_end_approach A.af (return_continuous d c t) hMapK)
  have Rlow:=cover_inverse_low A.af.h_pos hn Td Tm Rm RT TR Tp Tlow
  have hGcov:=actual_filled_fine_cover (t:=t) hd c (Q:=id) (Q':=id) C.openU C.openV hZF.isClosed
    differentiableOn_id differentiableOn_id hFd.differentiableOn C.maps C.proper
    (fun _ _=>by simp) (fun _ _=>rfl) (fun z hz=>hz.2)
  have hDmap:MapsTo F D W:=fun _ hz=>hz.2
  have hDCov:IsCoveringMap hDmap.restrict:=hGcov.2.2.2.1
  have hEq:X=D∩F⁻¹'Y:=by
    ext z;constructor
    · intro hz
      have hzF:F z∈Y:=M hz
      exact ⟨⟨hz.1,hzF.1,C.regularV hzF⟩,hzF⟩
    · intro hz
      refine ⟨hz.1.1,?_⟩
      intro h;exact hz.2.2 (hMapK h)
  have hwW:w∈W:=⟨C.containsL hwL,hwReg⟩
  have hFin:{z:ℂ|z∈D∧F z=w}.Finite:=((actual_iterate_fiber_finite hd c w t)).subset (fun _ hz=>hz.2)
  have hRegK:∀z∈K,F z=w→z∈D:=fun z hz he=>⟨C.containsK hz,by change F z∈W;rw[he];exact hwW⟩
  have he:e=n.toNat:=actual_fine_peripheral_degree_eq_regular_mark hn hD hW hFd.differentiableOn hDder hDmap hDCov hEq
    A B hK Tm Rm TR RT Te Re Tp Tlow Rlow ⟨hwL,hwW,hwCl⟩ hRegK hFin rfl
  have hePos:0<e:=by rw[he];omega
  have hnEq:n=(e:ℤ):=by omega
  obtain ⟨A₀⟩:=actual_ordinary_reflected_log E (show X⊆Kᶜ from fun _ hz=>hz.2) A
  obtain ⟨B₀⟩:=actual_ordinary_reflected_log E' (show Y⊆Lᶜ from fun _ hz=>hz.2) B
  obtain ⟨Z',b,_,_,_,_,_,bc,bm,bp,_,bLim⟩:=
    actual_reflected_peripheral_boundary A.af.h_pos hn Td Tm
      (fun z hz w hw h=>by have hh:=congrArg R h;simpa only[RT _ hz,RT _ hw] using hh) Tp Tlow
  refine ⟨hePos,φ,θ,φ',θ',P,Q,T,R,h,k,E,E',A,B,A₀,B₀,b,bc,bm,?_,Td,Rd,Tm,Rm,Te,Re,RT,TR,?_,bLim⟩
  · intro x;simpa only[hnEq,Int.cast_natCast] using bp x
  · intro z hz;simpa only[hnEq,Int.cast_natCast] using Tp z hz

end GeneralMultibrot.ActualDLInverseOrdinaryDegree
