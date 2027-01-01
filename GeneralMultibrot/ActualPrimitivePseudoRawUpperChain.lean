/- Source-only corrected-map integration; not a post-recovery kernel lock. -/
/- Exact physical raw bridge chain inside the retained regular prefix.
Every skipped interval between two successive true nontrivial
segments preserves the actual upstairs enlarged-island component.
The comparison uses the literal lifted curve, not a selected new
lift at each contact. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoSkippedUpperBridge
public import GeneralMultibrot.ActualPrimitivePseudoMarkedCover
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open scoped Classical unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedCover GeneralMultibrot.PrimitiveActualRegularCover
open GeneralMultibrot.PrimitiveActualGaloisAction GeneralMultibrot.PrimitiveActualGaloisFactor
open GeneralMultibrot.PrimitivePhysicalCyclicScale GeneralMultibrot.ActualPrimitivePseudoBaseMonodromy
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoPreparedPrefixLift
open GeneralMultibrot.ActualPrimitiveRetainedPrefixRegular GeneralMultibrot.ActualPrimitiveCertifiedPhysicalWalk
open GeneralMultibrot.ActualPrimitivePseudoPreparedIslandClamp GeneralMultibrot.ActualPrimitivePseudoSkippedUpperBridge
open GeneralMultibrot.ActualPrimitivePhysicalCollarClamp
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.PrimitiveQuantitative
namespace GeneralMultibrot.ActualPrimitivePseudoRawUpperChain
set_option maxHeartbeats 3800000
set_option Elab.async false
local notation "I₀"=>unitInterval
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
variable (ℓ:Q.W.data.Leaf)
local notation "T₀"=>Ioo (0:ℝ) (stop Q ℓ)
local notation "π₀"=>π (τ:=τ) Q.O.outer
local notation "X₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.X (τ:=τ) Q.O.outer
local notation "E₀"=>GeneralMultibrot.ActualPrimitivePseudoMarkedCover.E (τ:=τ) Q.O.outer
local notation "F₀"=>(criticalIter d c∘φ)^[τ*p]

def rawTime (k:ℕ)(hk:k≤(rawStop (Q.W.cert ℓ):ℕ)):T₀:=by
  refine ⟨(Q.W.cert ℓ).t k,((Q.W.cert ℓ).height k (hk.trans (rawStop (Q.W.cert ℓ)).isLt.le)).1,?_⟩
  have hle:(Q.W.cert ℓ).t k≤(Q.W.cert ℓ).W.left (lastIdx (Q.W.cert ℓ)):=by
    rw [(Q.W.cert ℓ).left]
    exact (Q.W.cert ℓ).ordered.monotoneOn (show k≤(Q.W.cert ℓ).N from hk.trans (rawStop (Q.W.cert ℓ)).isLt.le)
      (show (rawStop (Q.W.cert ℓ):ℕ)≤(Q.W.cert ℓ).N from (rawStop (Q.W.cert ℓ)).isLt.le) hk
  exact hle.trans_lt ((Q.W.cert ℓ).W.bounds (lastIdx (Q.W.cert ℓ))).2.1

def gapTime (k:ℕ)(hk:k<(rawStop (Q.W.cert ℓ):ℕ))(s:I₀):T₀:=by
  let x:=(Q.W.cert ℓ).t k
  let y:=(Q.W.cert ℓ).t (k+1)
  have hxy:x<y:=(Q.W.cert ℓ).ordered (hk.le.trans (rawStop (Q.W.cert ℓ)).isLt.le)
    ((Nat.succ_le_of_lt hk).trans (rawStop (Q.W.cert ℓ)).isLt.le) (by omega)
  have hA:x∈T₀:=(rawTime Q ℓ k hk.le).property
  have hB:y∈T₀:=(rawTime Q ℓ (k+1) (by omega)).property
  let t:=x+(s:ℝ)*(y-x)
  have hLow:x≤t:=by dsimp [t];nlinarith [mul_nonneg s.property.1 (sub_nonneg.2 hxy.le)]
  have hHigh:t≤y:=by dsimp [t];nlinarith [mul_le_mul_of_nonneg_right s.property.2 (sub_nonneg.2 hxy.le)]
  exact ⟨t,hA.1.trans_le hLow,hHigh.trans_lt hB.2⟩

theorem gapTime_cont (k:ℕ)(hk:k<(rawStop (Q.W.cert ℓ):ℕ)):Continuous (gapTime Q ℓ k hk):=by
  apply Continuous.subtype_mk
  change Continuous (fun s:I₀=>(Q.W.cert ℓ).t k+(s:ℝ)*((Q.W.cert ℓ).t (k+1)-(Q.W.cert ℓ).t k))
  fun_prop

theorem gapTime_zero (k:ℕ)(hk:k<(rawStop (Q.W.cert ℓ):ℕ)):gapTime Q ℓ k hk 0=rawTime Q ℓ k hk.le:=by
  apply Subtype.ext
  change (Q.W.cert ℓ).t k+(0:ℝ)*((Q.W.cert ℓ).t (k+1)-(Q.W.cert ℓ).t k)=(Q.W.cert ℓ).t k
  ring

theorem gapTime_one (k:ℕ)(hk:k<(rawStop (Q.W.cert ℓ):ℕ)):gapTime Q ℓ k hk 1=rawTime Q ℓ (k+1) (by omega):=by
  apply Subtype.ext
  change (Q.W.cert ℓ).t k+(1:ℝ)*((Q.W.cert ℓ).t (k+1)-(Q.W.cert ℓ).t k)=(Q.W.cert ℓ).t (k+1)
  ring

def Rbig (i:ZMod p):ℝ:=(Q.r (some (phase i))+Q.L.k (some (phase i)))/2
theorem Rbig_bounds (i:ZMod p):Q.r (some (phase i))<Rbig Q i∧Rbig Q i<Q.L.k (some (phase i)):=by
  have h:= (Q.hr (some (phase i))).2.trans (half_lt_self (Q.L.pos (some (phase i))))
  dsimp [Rbig];constructor <;> linarith

/-- The literal upper path on one skipped raw interval is in the
same actual enlarged punctured phase island at both ends. This holds
for both inside-island intervals and proper-trivial excursions. -/
theorem actual_skipped_interval_upper_same_component (Ex:EndExhaustion (U:=U) (K:=K) P h)
    {S:Type*}[TopologicalSpace S]{G:S→X₀}(hG:IsCoveringMap G)
    (F:S→E₀)(hF:Continuous F)(hComp:∀z,π₀ (F z)=G z)
    (L:C(T₀,S))(hL:∀t,F (L t)=prefixMap Q ℓ t)
    (k:Fin (Q.W.cert ℓ).N)(hk:(k:ℕ)<(rawStop (Q.W.cert ℓ):ℕ))(hSkip:k∉range (Q.W.cert ℓ).ix)
    (j:Fin Q.q₀)(hj:(Q.W.cert ℓ).label k=some j):
    L (rawTime Q ℓ ((k:ℕ)+1) (by omega))∈
      connectedComponentIn (G ⁻¹' large Q (ov (Q.e j)) (Rbig Q (ov (Q.e j))))
        (L (rawTime Q ℓ k hk.le)):=by
  let i:=ov (Q.e j)
  let R:=Rbig Q i
  let Γ:C(I₀,S):=⟨fun s=>L (gapTime Q ℓ k hk s),L.continuous.comp (gapTime_cont Q ℓ k hk)⟩
  have hΓ(s:I₀):(F (Γ s):ℂ)=Q.W.data.g ℓ ((Q.W.cert ℓ).t k+(s:ℝ)*((Q.W.cert ℓ).t ((k:ℕ)+1)-(Q.W.cert ℓ).t k)):=by
    change (F (L (gapTime Q ℓ k hk s)):ℂ)=_
    rw [hL]
    rfl
  have hEnd0:Γ 0=L (rawTime Q ℓ k hk.le):=congrArg L (gapTime_zero Q ℓ k hk)
  have hEnd1:Γ 1=L (rawTime Q ℓ ((k:ℕ)+1) (by omega)):=congrArg L (gapTime_one Q ℓ k hk)
  have hLabel:= ((Q.W.cert ℓ).skipped k hk hSkip).1
  have hj':(Q.W.cert ℓ).label ((k:ℕ)+1)=some j:=hLabel.symm.trans hj
  have hB:=Rbig_bounds Q i
  rw [←hEnd0,←hEnd1]
  rcases ((Q.W.cert ℓ).skipped k hk hSkip).2 with hStay|⟨γ,hEq,hInner,h0,h1,hPr,hTriv⟩
  · have hS:range Γ⊆G ⁻¹' large Q i R:=by
      rintro _ ⟨s,rfl⟩
      have hChron:(Q.W.cert ℓ).t k<(Q.W.cert ℓ).t ((k:ℕ)+1):=(Q.W.cert ℓ).ordered k.isLt.le k.isLt (by omega)
      have hT:(Q.W.cert ℓ).t k+(s:ℝ)*((Q.W.cert ℓ).t ((k:ℕ)+1)-(Q.W.cert ℓ).t k)∈Icc ((Q.W.cert ℓ).t k) ((Q.W.cert ℓ).t ((k:ℕ)+1)):=by
        constructor <;> nlinarith [mul_nonneg s.property.1 (sub_nonneg.2 hChron.le),mul_le_mul_of_nonneg_right s.property.2 (sub_nonneg.2 hChron.le)]
      have hM:=hStay hT
      rw [hj,Q.W.hA] at hM
      change Q.W.data.g ℓ _∈closure (Q.e j).val at hM
      change G (Γ s)∈large Q i R
      rw [←hComp]
      change (F₀ (F (Γ s):ℂ))∈fill (K:=K) (P:=P) (phase i) R
      rw [hΓ]
      exact actual_source_mark_inside_large Q j R hB.1 hM
    exact (isPreconnected_range Γ.continuous).subset_connectedComponentIn (mem_range_self 0) hS (mem_range_self 1)
  · have hΓ' :∀t,(F (Γ t):ℂ)=γ t:=fun t=>(hΓ t).trans (hEq t).symm
    rw [hj] at h0
    rw [hj'] at h1
    exact actual_trivial_gap_upper_same_component Q j R hB.1 hB.2 Ex hG F hF hComp Γ γ hΓ' hInner h0 h1 hTriv
/-- Every true raw contact with an inner label (below the last
retained start) projects into the same chosen enlarged actual mark. -/
theorem actual_upper_raw_contact_large
    {S:Type*}[TopologicalSpace S]{G:S→X₀}(F:S→E₀)(hComp:∀z,π₀ (F z)=G z)
    (L:C(T₀,S))(hL:∀t,F (L t)=prefixMap Q ℓ t)
    (k:ℕ)(hk:k≤(rawStop (Q.W.cert ℓ):ℕ))(j:Fin Q.q₀)(hj:(Q.W.cert ℓ).label k=some j):
    G (L (rawTime Q ℓ k hk))∈large Q (ov (Q.e j)) (Rbig Q (ov (Q.e j))) :=by
  have hAt:=(Q.W.cert ℓ).contact k (hk.trans (rawStop (Q.W.cert ℓ)).isLt.le)
  rw [hj,Q.W.hA] at hAt
  rw [←hComp]
  change F₀ (F (L (rawTime Q ℓ k hk)):ℂ)∈fill (K:=K) (P:=P) (phase (ov (Q.e j))) (Rbig Q (ov (Q.e j)))
  rw [hL]
  change F₀ (Q.W.data.g ℓ ((Q.W.cert ℓ).t k))∈_
  exact actual_source_mark_inside_large Q j _ (Rbig_bounds Q _).1 hAt

/-- Exact consecutive retained-edge bridge, including all intervening
skipped raw intervals of the actual same lifted leaf. In particular
the actual large-component representatives of the previous target
and the next source are identical. -/
theorem actual_consecutive_retained_upper_components (Ex:EndExhaustion (U:=U) (K:=K) P h)
    {S:Type*}[TopologicalSpace S]{G:S→X₀}(hG:IsCoveringMap G)
    (F:S→E₀)(hF:Continuous F)(hComp:∀z,π₀ (F z)=G z)
    (L:C(T₀,S))(hL:∀t,F (L t)=prefixMap Q ℓ t)
    (j j':Fin (Q.W.cert ℓ).W.n)(hnext:j.val+1=j'.val):
    let lo:ℕ:=((Q.W.cert ℓ).ix j).val+1
    let hi:ℕ:=((Q.W.cert ℓ).ix j').val
    have hHi:hi≤(rawStop (Q.W.cert ℓ):ℕ):=(Q.W.cert ℓ).ixMono.monotone (show j'≤lastIdx (Q.W.cert ℓ) from by change j'.val≤(Q.W.cert ℓ).W.n-1;omega)
    have hLo:lo≤(rawStop (Q.W.cert ℓ):ℕ):=(Nat.succ_le_of_lt ((Q.W.cert ℓ).ixMono (show j<j' from by omega))).trans hHi
    let i:=ov (Q.e ((Q.W.cert ℓ).W.src j'))
    connectedComponentIn (G ⁻¹' large Q i (Rbig Q i)) (L (rawTime Q ℓ lo hLo)) =
      connectedComponentIn (G ⁻¹' large Q i (Rbig Q i)) (L (rawTime Q ℓ hi hHi)) :=by
  dsimp
  let lo:ℕ:=((Q.W.cert ℓ).ix j).val+1
  let hi:ℕ:=((Q.W.cert ℓ).ix j').val
  have hLoHi:lo≤hi:=Nat.succ_le_of_lt ((Q.W.cert ℓ).ixMono (show j<j' from by omega))
  have hHiLe:(hi≤(rawStop (Q.W.cert ℓ):ℕ)):=(Q.W.cert ℓ).ixMono.monotone (show j'≤lastIdx (Q.W.cert ℓ) from by change j'.val≤(Q.W.cert ℓ).W.n-1;omega)
  have hLoLe:lo≤(rawStop (Q.W.cert ℓ):ℕ):=hLoHi.trans hHiLe
  let k:=(Q.W.cert ℓ).W.src j'
  let i:=ov (Q.e k)
  let B:Set S:=G ⁻¹' large Q i (Rbig Q i)
  have hLabel0:(Q.W.cert ℓ).label lo=some k:=((Q.W.cert ℓ).tgt j).trans ((Q.W.cert ℓ).W.chain j j' hnext)
  have hNo (v:ℕ)(hv:lo≤v)(hvh:v<hi): (⟨v,hvh.trans ((Q.W.cert ℓ).ix j').isLt⟩:Fin (Q.W.cert ℓ).N)∉range (Q.W.cert ℓ).ix:=by
    rintro ⟨t,ht⟩
    have h₁:j<t:=(Q.W.cert ℓ).ixMono.lt_iff_lt.1 (by change ((Q.W.cert ℓ).ix j).val<((Q.W.cert ℓ).ix t).val;rw [ht];exact hv)
    have h₂:t<j':=(Q.W.cert ℓ).ixMono.lt_iff_lt.1 (by rw [ht];exact hvh)
    omega
  have hLab(v:ℕ)(hv:lo≤v)(hvh:v≤hi):(Q.W.cert ℓ).label v=some k:=by
    induction v with
    | zero=>dsimp [lo] at hv;omega
    | succ v ih=>
      by_cases he:v+1=lo
      · rwa [he]
      · have hv':lo≤v:=by omega
        have hvh':v<hi:=by omega
        let x:Fin (Q.W.cert ℓ).N:=⟨v,hvh'.trans ((Q.W.cert ℓ).ix j').isLt⟩
        have hE:(Q.W.cert ℓ).label v=(Q.W.cert ℓ).label (v+1):=((Q.W.cert ℓ).skipped x (hvh'.trans_le hHiLe) (hNo v hv' hvh')).1
        exact hE.symm.trans (ih hv' hvh'.le)
  have hIn:L (rawTime Q ℓ lo hLoLe)∈B:=actual_upper_raw_contact_large Q ℓ F hComp L hL lo hLoLe k hLabel0
  have hSame(v:ℕ)(hv:lo≤v)(hvh:v≤hi):
      L (rawTime Q ℓ v (hvh.trans hHiLe))∈connectedComponentIn B (L (rawTime Q ℓ lo hLoLe)):=by
    induction v with
    | zero=>dsimp [lo] at hv;omega
    | succ v ih=>
      by_cases he:v+1=lo
      · have hE:L (rawTime Q ℓ (v+1) (hvh.trans hHiLe))=L (rawTime Q ℓ lo hLoLe):=by
          apply congrArg L
          apply Subtype.ext
          change (Q.W.cert ℓ).t (v+1)=(Q.W.cert ℓ).t lo
          rw [he]
        rw [hE]
        exact mem_connectedComponentIn hIn
      · have hv':lo≤v:=by omega
        have hvh':v<hi:=by omega
        let x:Fin (Q.W.cert ℓ).N:=⟨v,hvh'.trans ((Q.W.cert ℓ).ix j').isLt⟩
        have hV:=ih hv' hvh'.le
        have hX:=actual_skipped_interval_upper_same_component Q ℓ Ex hG F hF hComp L hL x
          (hvh'.trans_le hHiLe) (hNo v hv' hvh') k (hLab v hv' hvh'.le)
        have hEq:connectedComponentIn B (L (rawTime Q ℓ v (hvh'.le.trans hHiLe)))=
          connectedComponentIn B (L (rawTime Q ℓ lo hLoLe)) := (connectedComponentIn_eq hV).symm
        exact hEq ▸ hX
  exact connectedComponentIn_eq (hSame hi hLoHi le_rfl)
end GeneralMultibrot.ActualPrimitivePseudoRawUpperChain

