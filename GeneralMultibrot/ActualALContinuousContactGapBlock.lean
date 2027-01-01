/-
Continuous actual raw contact branches on a compact good-label block
determine one genuine proper homotopy between its completed gaps.
The homotopy uses the literal affine vertical paths, not a different
representative. Compact endpoint separation supplies properness.
-/
module
public import GeneralMultibrot.ActualCompactCompletedGapProper
@[expose] public section
noncomputable section
open Set Filter Topology Function Complex
open scoped unitInterval
open GeneralMultibrot.ActualCompactCompletedGapProper
namespace GeneralMultibrot.ActualALContinuousContactGapBlock
set_option maxHeartbeats 1400000
set_option Elab.async false
local notation "I₁"=>unitInterval
local notation "J" => {t : ℝ // t ∈ Ioo (0 : ℝ) 1}

/-- Both moving contour contact times are continuous on the same
compact transverse interval; the full joint rectangle remains in the
actual lift chart, its moving endpoint traces are in the forbidden
set, and each interior literal path misses that set. Then the same
entire proper class is retained along this block. -/
theorem actual_continuous_contact_gap_block
    (F O:Set ℂ)(P:ℂ→ℂ)(hP:ContinuousOn P O)
    {x₀ x₁:ℝ}(hx:x₀≤x₁)(l r:ℝ→ℝ)
    (hl:ContinuousOn l (Icc x₀ x₁))(hr:ContinuousOn r (Icc x₀ x₁))
    (hOrder:∀x∈Icc x₀ x₁,l x<r x)
    (hGood:∀x∈Icc x₀ x₁,∀t∈Icc (l x) (r x),(x:ℂ)+(t:ℂ)*Complex.I∈O)
    (hStart:∀x∈Icc x₀ x₁,P ((x:ℂ)+(l x:ℂ)*Complex.I)∈F)
    (hFinish:∀x∈Icc x₀ x₁,P ((x:ℂ)+(r x:ℂ)*Complex.I)∈F)
    (hInner:∀x∈Icc x₀ x₁,∀t∈Ioo (l x) (r x),P ((x:ℂ)+(t:ℂ)*Complex.I)∉F):
    ∃G:I₁×J→↥(Fᶜ),IsProperMap G∧
      (∀u:J,(G (0,u):ℂ)=P ((x₀:ℂ)+((l x₀+(u:ℝ)*(r x₀-l x₀)):ℂ)*Complex.I))∧
      ∀u:J,(G (1,u):ℂ)=P ((x₁:ℂ)+((l x₁+(u:ℝ)*(r x₁-l x₁)):ℂ)*Complex.I):=by
  let x:I₁→ℝ:=fun s=>x₀+(s:ℝ)*(x₁-x₀)
  have hxc:Continuous x:=by unfold x;fun_prop
  have hxI(s:I₁):x s∈Icc x₀ x₁:=by
    constructor
    · change x₀≤x₀+(s:ℝ)*(x₁-x₀)
      nlinarith [mul_nonneg s.property.1 (sub_nonneg.mpr hx)]
    · change x₀+(s:ℝ)*(x₁-x₀)≤x₁
      nlinarith [mul_nonneg (sub_nonneg.mpr s.property.2) (sub_nonneg.mpr hx)]
  have hx0:x 0=x₀:=by change x₀+0*(x₁-x₀)=x₀;ring
  have hx1:x 1=x₁:=by change x₀+1*(x₁-x₀)=x₁;ring
  have hlc:Continuous (fun s:I₁=>l (x s)):=hl.comp_continuous hxc hxI
  have hrc:Continuous (fun s:I₁=>r (x s)):=hr.comp_continuous hxc hxI
  let τ:I₁×I₁→ℝ:=fun su=>l (x su.1)+(su.2:ℝ)*(r (x su.1)-l (x su.1))
  have hτc:Continuous τ:=
    (hlc.comp continuous_fst).add
      ((continuous_subtypeVal.comp continuous_snd).mul
        ((hrc.comp continuous_fst).sub (hlc.comp continuous_fst)))
  have hτI(s u:I₁):τ (s,u)∈Icc (l (x s)) (r (x s)):=by
    have hd:=sub_pos.2 (hOrder _ (hxI s))
    constructor
    · change l (x s)≤l (x s)+(u:ℝ)*(r (x s)-l (x s))
      nlinarith [mul_nonneg u.property.1 hd.le]
    · change l (x s)+(u:ℝ)*(r (x s)-l (x s))≤r (x s)
      nlinarith [mul_nonneg (sub_nonneg.mpr u.property.2) hd.le]
  have hτ0(s:I₁):τ (s,0)=l (x s):=by change l (x s)+0*(r (x s)-l (x s))=l (x s);ring
  have hτ1(s:I₁):τ (s,1)=r (x s):=by change l (x s)+1*(r (x s)-l (x s))=r (x s);ring
  have hτOpen(s u:I₁)(hu₀:u≠0)(hu₁:u≠1):τ (s,u)∈Ioo (l (x s)) (r (x s)):=by
    have hu0:0<(u:ℝ):=lt_of_le_of_ne u.property.1 (fun h=>hu₀ (Subtype.ext h.symm))
    have hu1:(u:ℝ)<1:=lt_of_le_of_ne u.property.2 (fun h=>hu₁ (Subtype.ext h))
    have hd:=sub_pos.2 (hOrder _ (hxI s))
    constructor
    · change l (x s)<l (x s)+(u:ℝ)*(r (x s)-l (x s))
      nlinarith [mul_pos hu0 hd]
    · change l (x s)+(u:ℝ)*(r (x s)-l (x s))<r (x s)
      nlinarith [mul_pos (sub_pos.2 hu1) hd]
  let z:I₁×I₁→ℂ:=fun su=>(x su.1:ℂ)+(τ su:ℂ)*Complex.I
  have hzc:Continuous z:=
    (Complex.continuous_ofReal.comp (hxc.comp continuous_fst)).add
      ((Complex.continuous_ofReal.comp hτc).mul_const Complex.I)
  let H:C(I₁×I₁,ℂ):=⟨P∘z,hP.comp_continuous hzc
    (fun su=>hGood _ (hxI su.1) _ (hτI su.1 su.2))⟩
  have h0(s:I₁):H (s,0)∉Fᶜ:=by
    change ¬ P ((x s:ℂ)+(τ (s,0):ℂ)*Complex.I)∉F
    rw [hτ0]
    exact not_not_intro (hStart _ (hxI s))
  have h1(s:I₁):H (s,1)∉Fᶜ:=by
    change ¬ P ((x s:ℂ)+(τ (s,1):ℂ)*Complex.I)∉F
    rw [hτ1]
    exact not_not_intro (hFinish _ (hxI s))
  have hOp(s:I₁)(u:J):H (s,gapIncl u)∈Fᶜ:=by
    have hne0:gapIncl u≠0:=fun h=>u.property.1.ne' (congrArg Subtype.val h)
    have hne1:gapIncl u≠1:=fun h=>u.property.2.ne (congrArg Subtype.val h)
    exact hInner _ (hxI s) _ (hτOpen s _ hne0 hne1)
  obtain ⟨G,hG,hRead⟩:=actual_compact_completed_gap_proper H H.continuous (Fᶜ) h0 h1 hOp
  refine ⟨G,hG,?_,?_⟩
  · intro u
    rw [hRead]
    change P ((x 0:ℂ)+(τ (0, gapIncl u):ℂ)*Complex.I)=_
    simp [τ, hx0, gapIncl]
  · intro u
    rw [hRead]
    change P ((x 1:ℂ)+(τ (1, gapIncl u):ℂ)*Complex.I)=_
    simp [τ, hx1, gapIncl]

end GeneralMultibrot.ActualALContinuousContactGapBlock
