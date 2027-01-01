/-
The real five consecutive KL dynasty segments and the clock
growth needed in §2.5. Induced counts are measured in the actual
first-child W0 of the chosen base, not in absolute polynomial
time.
-/
module
public import GeneralMultibrot.ActualKLAllDynastyTelescopes
public import GeneralMultibrot.ActualKLConsecutiveVisits
public import GeneralMultibrot.ActualKLBaseLandingExtension

@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.ActualKLBaseLandingExtension
open GeneralMultibrot.ActualKLDynastyNest GeneralMultibrot.ActualKLTravelTimes
open GeneralMultibrot.ActualKLRelativeTravelTimes GeneralMultibrot.ActualKLRelativeGrowth
open GeneralMultibrot.ActualKLConsecutiveVisits GeneralMultibrot.ActualKLAllDynastyTelescopes
open GeneralMultibrot.ActualPairedModifiedNest GeneralMultibrot.ActualPrimitivePrincipalCensus
open GeneralMultibrot.ActualSharedRelativeChartSelection GeneralMultibrot.ActualStrongPairedSatellite
open GeneralMultibrot.ActualNoncentralFirstKingdom GeneralMultibrot.ActualPrimitiveSmallCap
open GeneralMultibrot.ActualLittleConnected GeneralMultibrot.RepellingLandingMotion
namespace GeneralMultibrot.ActualKLOrbitWindow
set_option maxHeartbeats 6000000
attribute [local instance] Classical.propDecidable

theorem actual_depth_chain_images {d:ℕ} (hd:2 ≤ d)
    {c b:ℂ} (hc:c∈RepellingInfinite d) (hb:ExactPeriodicPoint d c b 1)
    {R:ℝ} (hR:0 < R) (depth time:ℕ→ℕ)
    (hD:∀i,depth (i+1)=depth i+time i)
    (hHit:∀i,criticalOrbit d c (time i)∈centralPiece hd c b R (depth i)):
    Monotone depth∧∀i j:ℕ,i ≤ j→
      (criticalIter d c)^[depth j-depth i] '' centralPiece hd c b R (depth j)=centralPiece hd c b R (depth i):=by
  let f:=criticalIter d c
  let Y:=centralPiece hd c b R
  have hMono:Monotone depth:=monotone_nat_of_le_succ fun i=>by rw [hD];omega
  have hOne(i:ℕ):f^[time i] '' Y (depth (i+1))=Y (depth i):=by
    have heq:Y (depth i+time i)=connectedComponentIn (f^[time i] ⁻¹' Y (depth i)) 0:=
      (actual_inverse_central_piece_at_depth hd hc hb 0 (hHit i)).symm
    rw [hD,heq]
    have hProps:=actual_central_piece_base_properties (l:=depth i) hd hc hb hR
    have he:=phase_image_component hd c (i:=time i) le_rfl hProps.1 hProps.2.2.1 (a:=0) (hHit i)
    have hC:connectedComponentIn (Y (depth i)) (criticalOrbit d c (time i))=Y (depth i):=
      subset_antisymm (connectedComponentIn_subset _ _) (hProps.2.1.subset_connectedComponentIn (hHit i) subset_rfl)
    change connectedComponentIn (centralPiece hd c b R (depth i)) ((criticalIter d c)^[time i] 0)=centralPiece hd c b R (depth i) at hC
    simpa only [Nat.sub_self,iterate_zero,id_eq,preimage_id,hC,f,Y] using he
  refine ⟨hMono,?_⟩
  intro i j hij
  induction j with
  | zero =>
    have he:i=0:=by omega
    subst i
    simp
  | succ j ih =>
    by_cases h:i=j+1
    · subst i
      simp
    · have hj:i ≤ j:=by omega
      have hSub:depth i ≤ depth j:=hMono hj
      have he:depth (j+1)-depth i=(depth j-depth i)+time j:=by rw [hD];omega
      change f^[depth (j+1)-depth i] '' Y (depth (j+1))=Y (depth i)
      rw [he]
      calc
        f^[depth j-depth i+time j] '' Y (depth (j+1))=
            f^[depth j-depth i] '' (f^[time j] '' Y (depth (j+1))):=by rw [image_image,iterate_add];rfl
        _=Y (depth i):=by rw [hOne j];exact ih hj

theorem actual_kl_five_segment_window_exists {d n:ℕ} (hd:2 ≤ d)
    {a b:ℂ} {S:StrongPairedReturn d hd a b n} {C:SharedRelativeCharts S} {R R':ℝ}
    {V W:ℕ→PrincipalState C R R'} {r k t:ℕ→ℕ}
    (h:∀i:ℕ,PairedKLDynastyStep (V i) (W i) (V (i+1)) (r i) (k i) (t i))
    {q m:ℕ} (hq:5 ≤ q) (hm:m < 2^(q-5)):
    let B:=centralPiece hd C.Ca.a (C.Ca.J C.x) R ((W 0).1+1)
    ∃depth time:ℕ→ℕ,∃ell:ℕ→ℕ,
      (∀i,depth (2*i)=(V i).1+1∧depth (2*i+1)=(W i).1+1)∧
      (∀i,time (2*i)=r i∧time (2*i+1)=t i)∧
      (∀i,depth (i+1)=depth i+time i)∧
      (∀i j:ℕ,i ≤ j→(criticalIter d C.Ca.a)^[depth j-depth i] ''
        centralPiece hd C.Ca.a (C.Ca.J C.x) R (depth j)=centralPiece hd C.Ca.a (C.Ca.J C.x) R (depth i))∧
      (∀i:ℕ,depth i < depth (i+1))∧
      let N:=2*q+1
      let p:=depth (2*q)-depth 0
      let s:=fun v:ℕ=>depth N-depth (N-v)
      p ≤ ell 0∧0 < ell 0∧ell 0 ≤ s 4∧
      (∀i:ℕ,p ≤ i→i < ell 0→criticalOrbit d C.Ca.a i∉B)∧
      (∀j ≤ m,ell j < s 5∧criticalOrbit d C.Ca.a (ell j)∈B)∧
      (∀j < m,ell j < ell (j+1))∧
      (∀j < m,∀i:ℕ,ell j < i→i < ell (j+1)→criticalOrbit d C.Ca.a i∉B)∧
      (∀i j:ℕ,i ≤ j→j ≤ m→visits d C.Ca.a B (criticalOrbit d C.Ca.a (ell i)) (ell j-ell i)=j-i)∧
      (∀v < 5,m < visits d C.Ca.a B (criticalOrbit d C.Ca.a (s v)) (s (v+1)-s v))∧
      m < visits d C.Ca.a B 0 (r (q-3)):=by
  classical
  let Y:=centralPiece hd C.Ca.a (C.Ca.J C.x) R
  let B:=Y ((W 0).1+1)
  let N:=2*q+1
  have hAnti:=actual_fixed_central_piece_antitone hd (V 0).2.ha.1 (V 0).2.hx (V 0).2.hR
  obtain ⟨depth,enlargement,time,hdp,he0,heven,htim,hE,hD,hExtD,hHit,hExt⟩:=
    actual_kl_dynasty_enlargement_chain hd h
  obtain ⟨hMono,hImg⟩:=actual_depth_chain_images hd (V 0).2.ha (V 0).2.hx (V 0).2.hR depth time hD hHit
  have hPos(i:ℕ):0 < time i:=by
    rcases every_even_or_odd i with ⟨u,rfl⟩|⟨u,rfl⟩
    · rw [(htim u).1];have:2 ≤ r u:=(h u).1;omega
    · rw [(htim u).2];have:r u*k u < t u:=(h u).2.2.1;omega
  have hStrict(i:ℕ):depth i < depth (i+1):=by rw [hD];have:=hPos i;omega
  let p:=depth (2*q)-depth 0
  let s:=fun v:ℕ=>depth N-depth (N-v)
  let count:=visits d C.Ca.a B 0
  have hClockR(l:ℕ)(hl:q-3 ≤ l):m < count (r l):=by
    let V'(i:ℕ):=V (i+1)
    let W'(i:ℕ):=W (i+1)
    let r'(i:ℕ):=r (i+1)
    let k'(i:ℕ):=k (i+1)
    let t'(i:ℕ):=t (i+1)
    have hShift(i:ℕ):PairedKLDynastyStep (V' i) (W' i) (V' (i+1)) (r' i) (k' i) (t' i):=h (i+1)
    have hBase:((W 0).1+1) ≤ (V' 0).1+1:=by
      have hh:(V 1).1=(W 0).1+t 0:=(h 0).2.2.2.2.2.1.1
      change (W 0).1+1≤(V 1).1+1
      omega
    obtain ⟨ss,hs0,hsStep,hsH,hsB,hsGrow,hsExp,hrExp⟩:=actual_kl_relative_growth hd hShift hBase
    have hl2:2 ≤ l:=by omega
    have hh:=hrExp (l-2)
    have hg:2^(l-2) ≤ count (r l):=by
      simpa only [r',count,B,show l-2+1+1=l by omega] using hh
    exact hm.trans_le ((pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℕ)) (by omega)).trans hg)
  have hClockT(l:ℕ)(hl:q-3 ≤ l):m < count (t l):=by
    have hrk:r l ≤ r l*k l:=Nat.le_mul_of_pos_right _ (h l).2.1
    have hrt:r l ≤ t l:=hrk.trans (h l).2.2.1.le
    exact (hClockR l hl).trans_le (visits_mono _ _ _ _ hrt)
  have hCountSeg(v:ℕ)(hv:v < 5):m < visits d C.Ca.a B (criticalOrbit d C.Ca.a (s v)) (s (v+1)-s v):=by
    let j:=N-(v+1)
    have hj:j+1=N-v:=by dsimp [j,N];omega
    have hjN:j+1 ≤ N:=by dsimp [j];omega
    have hLE:depth j ≤ depth (j+1):=hMono (by omega)
    have hLE2:depth (j+1) ≤ depth N:=hMono hjN
    have hsLen:s (v+1)-s v=time j:=by
      have e:=hD j
      dsimp [s]
      rw [←hj]
      change depth N-depth j-(depth N-depth (j+1))=time j
      omega
    have h0W:(0:ℂ)∈Y (depth N):=(actual_central_piece_base_properties hd (V 0).2.ha (V 0).2.hx (V 0).2.hR).2.2.2.2
    have hMark:criticalOrbit d C.Ca.a (s v)∈Y (depth (j+1)):=by
      change criticalOrbit d C.Ca.a (s v)∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (depth (j+1))
      rw [←hImg (j+1) N hjN,hj]
      exact ⟨0,h0W,rfl⟩
    have hB0:((W 0).1+1)=depth 1:=((hdp 0).2).symm
    have hBase:((W 0).1+1)+time j ≤ depth (j+1):=by
      rw [hB0,hD j]
      have ee:depth 1≤depth j:=hMono (by dsimp [j,N];omega)
      exact Nat.add_le_add_right ee _
    have hCountEq:visits d C.Ca.a B (criticalOrbit d C.Ca.a (s v)) (time j)=count (time j):=
      actual_central_piece_visit_count hd (V 0).2.ha (V 0).2.hx (V 0).2.hR hBase hMark
    rw [hsLen,hCountEq]
    rcases every_even_or_odd j with ⟨l,he⟩|⟨l,he⟩
    · rw [he,(htim l).1]
      exact hClockR l (by dsimp [j,N] at he;omega)
    · rw [he,(htim l).2]
      exact hClockT l (by dsimp [j,N] at he;omega)
  obtain ⟨ss,hs0,hsDef,hsT,hsR,hsG,_⟩:=actual_kl_travel_time_growth hd h
  have hWD(i:ℕ):(W i).1=(V i).1+r i:=(h i).2.2.2.2.1.1
  have hVD(i:ℕ):(V (i+1)).1=(W i).1+t i:=(h i).2.2.2.2.2.1.1
  have hSum(i:ℕ):(W i).1 ≤ (V 0).1+ss (i+1):=by
    induction i with
    | zero =>
      have h1:=hWD 0
      have h2:=hsG 0
      omega
    | succ i ih =>
      have h1:=hWD (i+1)
      have h2:=hVD i
      have h3:=hsDef i
      have h4:=hsG (i+1)
      omega
  have hPL:p ≤ s 4:=by
    have hS:=hSum (q-2)
    have hSr:=hsT (q-1)
    have hR:=hsR (q-1)
    have hDepthN:depth N=(W q).1+1:=(hdp q).2
    have hD4:depth (N-4)=(W (q-2)).1+1:=by
      rw [show N-4=2*(q-2)+1 by dsimp [N];omega]
      exact (hdp (q-2)).2
    have hD0:depth 0=(V 0).1+1:=(hdp 0).1
    have hDq:depth (2*q)=(V q).1+1:=(hdp q).1
    have hw:=hWD q
    rw [show q-2+1=q-1 by omega] at hS
    rw [show q-1+1=q by omega] at hR
    dsimp [p,s]
    rw [hDq,hD0,hDepthN,hD4]
    omega
  have hPosP:0 < p:=by
    have hDlt:depth 0 < depth (2*q):=lt_of_lt_of_le (hStrict 0) (hMono (by omega:1 ≤ 2*q))
    dsimp [p]
    omega
  have hS4:s 4 < s 5:=by
    have hDlt:depth (N-5) < depth (N-4):=by
      simpa only [show N-5+1=N-4 by dsimp [N];omega] using hStrict (N-5)
    have hDle:depth (N-4) ≤ depth N:=hMono (by omega)
    dsimp [s]
    omega
  have hMark4:criticalOrbit d C.Ca.a (s 4)∈B:=by
    have hZero:(0:ℂ)∈Y (depth N):=(actual_central_piece_base_properties hd (V 0).2.ha (V 0).2.hx (V 0).2.hR).2.2.2.2
    have hIn:criticalOrbit d C.Ca.a (s 4)∈Y (depth (N-4)):=by
      change criticalOrbit d C.Ca.a (s 4)∈centralPiece hd C.Ca.a (C.Ca.J C.x) R (depth (N-4))
      rw [←hImg (N-4) N (by omega)]
      exact ⟨0,hZero,rfl⟩
    have hLe:((W 0).1+1) ≤ depth (N-4):=by
      rw [←(hdp 0).2]
      exact hMono (by dsimp [N];omega)
    exact hAnti hLe hIn
  let ex:Prop:=∃u:ℕ,p ≤ u∧criticalOrbit d C.Ca.a u∈B
  have hEx:ex:=⟨s 4,hPL,hMark4⟩
  let a0:=Nat.find hEx
  have ha0:p ≤ a0:=(Nat.find_spec hEx).1
  have haHit:criticalOrbit d C.Ca.a a0∈B:=(Nat.find_spec hEx).2
  have ha4:a0 ≤ s 4:=Nat.find_min' hEx ⟨hPL,hMark4⟩
  have hBefore(i:ℕ)(hi:p ≤ i)(hiA:i < a0):criticalOrbit d C.Ca.a i∉B:=fun hz=>
    (not_le_of_gt hiA) (Nat.find_min' hEx ⟨hi,hz⟩)
  have hLarge:m < visits d C.Ca.a B (criticalOrbit d C.Ca.a a0) (s 5-a0):=by
    have hSum:=visits_add d C.Ca.a B (criticalOrbit d C.Ca.a a0) (s 4-a0) (s 5-s 4)
    have hOrb:(criticalIter d C.Ca.a)^[s 4-a0] (criticalOrbit d C.Ca.a a0)=criticalOrbit d C.Ca.a (s 4):=by
      simp only [criticalOrbit,←iterate_add_apply,Nat.sub_add_cancel ha4]
    rw [hOrb,show s 4-a0+(s 5-s 4)=s 5-a0 by omega] at hSum
    have hh:m<visits d C.Ca.a B (criticalOrbit d C.Ca.a (s 4)) (s 5-s 4):=hCountSeg 4 (by omega)
    omega
  have hSmall:m ≤ visits d C.Ca.a B (criticalOrbit d C.Ca.a a0) ((s 5-1)-a0):=by
    have e:(s 5-1)-a0+1=s 5-a0:=by omega
    rw [←e,visits] at hLarge
    split_ifs at hLarge <;> omega
  obtain ⟨ell,hEll0,hHits,hInc,hCons,hWin⟩:=actual_select_consecutive_visits (by omega:a0 ≤ s 5-1) haHit hSmall
  refine ⟨depth,time,ell,hdp,htim,hD,hImg,hStrict,?_,?_,?_,?_,?_,hInc,hCons,hWin,hCountSeg,hClockR (q-3) le_rfl⟩
  · rwa [hEll0]
  · rw [hEll0]
    omega
  · rwa [hEll0]
  · simpa only [hEll0] using hBefore
  · intro j hj
    change ell j<s 5∧criticalOrbit d C.Ca.a (ell j)∈B
    exact ⟨by have:ell j≤s 5-1:=(hHits j hj).2.1;omega,(hHits j hj).2.2⟩

end GeneralMultibrot.ActualKLOrbitWindow
