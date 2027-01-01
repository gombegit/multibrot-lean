/- Actual positive ordinary circular ordering calibrates every
integer inverse marker of the reflected (negative-angle) real
cover. The complete finite ordered family forces the integer
labels exactly, including the wraparound. -/
module
public import GeneralMultibrot.ActualDLPhysicalMarkDegreeFiberChart
public import GeneralMultibrot.ActualDLOrdinaryGlobalOrder
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function
open GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.ActualDynamicalRayOrder GeneralMultibrot.ActualCoLandingPeriod
open GeneralMultibrot.ActualAKLSGlobalHybridCircularLabels
namespace GeneralMultibrot.ActualDLOrderedIntegerMarks
set_option maxHeartbeats 1400000

/-- The reflected strip real axis has the exact common negative
ordinary angle coordinate, anchored at any true marked point. -/
theorem actual_axis_anchor_coordinate {θ P:ℂ→ℂ}{h:ℝ}(R:ReflectedOrdinaryEnd θ P h)
    {a B:ℝ}(ha:R.axisPhase a=phaseAngle B):
    ∃S:ℝ→ℝ,Continuous S∧StrictMono S∧Surjective S∧S a=0∧
      (∀x,S (x+1)=S x+1)∧∀x,R.axisPhase x=phaseAngle (B-S x):=by
  let S:ℝ→ℝ:=fun x=>(R.b a-R.b x)/(2*Real.pi)
  have hS:Continuous S:=(continuous_const.sub R.bc).div_const _
  have hM:StrictMono S:=fun x y hxy=>(div_lt_div_iff_of_pos_right Real.two_pi_pos).2 (sub_lt_sub_left (R.ba hxy) _)
  have h0:S a=0:=by simp[S]
  have hP:∀x,S (x+1)=S x+1:=by
    intro x;dsimp[S];rw[R.bp];field_simp[Real.two_pi_pos.ne'];ring
  have hSur:Surjective S:=actual_periodic_real_cover_surjective (e:=1) (by omega) hS (by simpa using hP)
  refine ⟨S,hS,hM,hSur,h0,hP,fun x=>?_⟩
  have hEq:R.b x=R.b a-2*Real.pi*S x:=by dsimp[S];field_simp[Real.two_pi_pos.ne'];ring
  calc
    R.axisPhase x=R.axisPhase a*phaseAngle (-S x):=by
      rw[ReflectedOrdinaryEnd.axisPhase,ReflectedOrdinaryEnd.axisPhase,phaseAngle,←exp_add]
      congr 1
      rw[hEq];push_cast;ring
    _=phaseAngle (B-S x):=by rw[ha,←phaseAngle_add]; rfl

/-- Literal d^s degree on real strip and complete positively
ordered ordinary marks. In negative reflected-strip direction
the jth positive-circle point is exactly j integer levels back. -/
theorem actual_ordered_integer_mark_calibration {D:ℕ}(hD:0<D)
    {θ P:ℂ→ℂ}{h:ℝ}(R:ReflectedOrdinaryEnd θ P h)
    (B:Fin D→ℝ)(hB:StrictMono B)
    (hB1:∀i,B i<B ⟨0,hD⟩+1)
    {a:ℝ}(ha:R.axisPhase a=phaseAngle (B ⟨0,hD⟩))
    {b:ℝ→ℝ}(hb:StrictMono b)(hbP:∀x,b (x+1)=b x+(D:ℝ))
    (hMarks:∀i x,R.axisPhase x=phaseAngle (B i)→∃j:ℤ,b a-b x=j):
    ∃S:ℝ→ℝ,∃u:Fin D→ℝ,Continuous S∧StrictMono S∧Surjective S∧S a=0∧
      (∀x,S (x+1)=S x+1)∧(∀x,R.axisPhase x=phaseAngle (B ⟨0,hD⟩-S x))∧
      StrictAnti u∧(∀i,u i∈Ioc (a-1) a)∧(∀i,S (u i)=B ⟨0,hD⟩-B i)∧
      (∀i,R.axisPhase (u i)=phaseAngle (B i))∧(∀i,b (u i)=b a-i.val):=by
  classical
  let i₀:Fin D:=⟨0,hD⟩
  obtain ⟨S,hSc,hSm,hSs,hSa,hSP,hPhase⟩:=actual_axis_anchor_coordinate R ha
  choose u hu using fun i:Fin D=>hSs (B i₀-B i)
  have hUA:StrictAnti u:=by
    intro i j hij
    apply hSm.lt_iff_lt.1
    rw[hu,hu];linarith[hB hij]
  have hS1:S (a-1)= -1:=by
    have hh:=hSP (a-1)
    rw[show a-1+1=a by ring,hSa] at hh
    linarith
  have hUI(i:Fin D):u i∈Ioc (a-1) a:=by
    refine ⟨hSm.lt_iff_lt.1 ?_,hSm.le_iff_le.1 ?_⟩
    · rw[hS1,hu];linarith[hB1 i]
    · have hle : i₀ ≤ i:=Nat.zero_le _
      rw[hSa,hu]
      linarith[hB.monotone hle]
  have hPh(i:Fin D):R.axisPhase (u i)=phaseAngle (B i):=by
    rw[hPhase,hu];congr 1;ring
  choose n hn using fun i:Fin D=>hMarks i (u i) (hPh i)
  have hbA1:b (a-1)=b a-D:=by
    have hh:=hbP (a-1)
    rw[show a-1+1=a by ring] at hh
    linarith
  have hnI(i:Fin D):0≤n i∧n i<(D:ℤ):=by
    have h1:0≤(n i:ℝ):=by rw[←hn];linarith[hb.monotone (hUI i).2]
    have h2:(n i:ℝ)<D:=by rw[←hn];linarith[hb (hUI i).1,hbA1]
    exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩
  let F:Fin D→Fin D:=fun i=>⟨(n i).toNat,by have hh:=hnI i;omega⟩
  have hFm:StrictMono F:=by
    intro i j hij
    have hR:(n i:ℝ)<n j:=by rw[←hn,←hn];linarith[hb (hUA hij)]
    have hZ:n i<n j:=by exact_mod_cast hR
    change (n i).toNat<(n j).toNat
    have hi:=hnI i;have hj:=hnI j;omega
  have he:F=id:=hFm.eq_id
  have hN(i:Fin D):(n i:ℝ)=i.val:=by
    have hE:=congrArg Fin.val (congrFun he i)
    change (n i).toNat=i.val at hE
    have hi:=hnI i
    have he':n i=(i.val:ℤ):=by omega
    exact_mod_cast he'
  exact ⟨S,u,hSc,hSm,hSs,hSa,hSP,hPhase,hUA,hUI,hu,hPh,fun i=>by linarith[hn i,hN i]⟩

end GeneralMultibrot.ActualDLOrderedIntegerMarks
