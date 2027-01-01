/-
Private general-degree Multibrot. The complete actual ideal side of
a flower is an open real interval in any ordinary rotated Cayley
coordinate with pole inside a DISJOINT ideal interval. Thus no
artificial finite endpoint or width truncation is inserted.
-/
module
public import GeneralMultibrot.ActualDiskRectangleExistence

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualDiskMarkedWidth GeneralMultibrot.ActualDiskRectangleExistence
open GeneralMultibrot.SatelliteTwoCoords (chi)
noncomputable section
namespace GeneralMultibrot.ActualDiskRealLabels
set_option maxHeartbeats 1800000

/-- Actual nonempty relatively open connected ideal circle interval. -/
structure CircleSide (A:Set ℂ):Prop where
  nonempty:A.Nonempty
  conn:IsPreconnected A
  norm:∀z∈A,‖z‖=1
  openSide:∀z∈A,∃W:Set ℂ,IsOpen W∧z∈W∧W∩{z:ℂ|‖z‖=1}⊆A

def realLabels (p:ℂ)(A:Set ℂ):Set ℝ:={x|realMark p x∈A}

/-- A pole chosen inside a different true open side has a definite
neighborhood excluded by the entire side under consideration. -/
theorem side_away_from_other {A B:Set ℂ}(HA:CircleSide A)(HB:CircleSide B)
    (hDis:Disjoint A B){p:ℂ}(hp:p∈B):∃ε>0,∀z∈A,ε≤dist z p := by
  obtain ⟨W,hW,hpW,hWB⟩:=HB.openSide p hp
  obtain ⟨ε,hε,hBall⟩:=Metric.mem_nhds_iff.1 (hW.mem_nhds hpW)
  exact ⟨ε,hε,fun z hz=>le_of_not_gt fun he=>disjoint_left.1 hDis hz (hWB ⟨hBall he,HA.norm z hz⟩)⟩

theorem realLabels_isOpen {p:ℂ}(hp:‖p‖=1){A:Set ℂ}(HA:CircleSide A):
    IsOpen (realLabels p A) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨W,hW,hxW,hWA⟩:=HA.openSide _ hx
  exact Filter.mem_of_superset ((realMark_continuous p).continuousAt.tendsto (hW.mem_nhds hxW))
    (fun y hy=>hWA ⟨hy,realMark_norm hp y⟩)

theorem realLabels_image {p:ℂ}(hp:‖p‖=1){A:Set ℂ}(HA:CircleSide A)(hpA:p∉A):
    realLabels p A=(fun z:ℂ=>(toHP p z).re) '' A := by
  ext x;constructor
  · intro hx
    exact ⟨realMark p x,hx,by change (toHP p (realMark p x)).re=x;rw [toHP_realMark hp x];simp⟩
  · rintro ⟨z,hz,rfl⟩
    have he:realMark p (toHP p z).re=z:=(realMark_toHP hp (HA.norm z hz) (fun h=>hpA (h ▸ hz))).2
    change realMark p (toHP p z).re∈A
    rw [he];exact hz

theorem realLabels_isPreconnected {p:ℂ}(hp:‖p‖=1){A:Set ℂ}(HA:CircleSide A)(hpA:p∉A):
    IsPreconnected (realLabels p A) := by
  rw [realLabels_image hp HA hpA]
  exact HA.conn.image _ (continuous_re.comp_continuousOn (fun z hz=>
    (toHP_continuousAt hp (fun h=>hpA (h ▸ hz))).continuousWithinAt))

theorem realLabels_nonempty {p:ℂ}(hp:‖p‖=1){A:Set ℂ}(HA:CircleSide A)(hpA:p∉A):
    (realLabels p A).Nonempty := by
  rw [realLabels_image hp HA hpA]
  exact HA.nonempty.image _

theorem realLabels_exact_image {p:ℂ}(hp:‖p‖=1){A:Set ℂ}(HA:CircleSide A)(hpA:p∉A):
    realMark p '' realLabels p A=A := by
  refine subset_antisymm (fun _ hz=>by obtain ⟨x,hx,rfl⟩:=hz;exact hx) ?_
  intro z hz
  have he:realMark p (toHP p z).re=z:=(realMark_toHP hp (HA.norm z hz) (fun h=>hpA (h ▸ hz))).2
  exact ⟨(toHP p z).re,by change realMark p (toHP p z).re∈A;rw [he];exact hz,he⟩

theorem realMark_distance {p:ℂ}(hp:‖p‖=1)(x:ℝ):dist (realMark p x) p=2/‖(x:ℂ)+I‖ := by
  have hx:=real_add_I_ne x
  have he:chi (x:ℂ)-1=(-2*I)/((x:ℂ)+I):=by rw [chi];field_simp;ring
  rw [dist_eq_norm,realMark,fromHP,show p*chi (x:ℂ)-p=p*(chi (x:ℂ)-1) by ring,
    he,norm_mul,hp,one_mul,norm_div,norm_mul,norm_I,mul_one]
  norm_num

theorem realLabels_bounded {p:ℂ}(hp:‖p‖=1){A:Set ℂ}{ε:ℝ}(hε:0<ε)
    (hAway:∀z∈A,ε≤dist z p):BddBelow (realLabels p A)∧BddAbove (realLabels p A) := by
  have hAbs (x:ℝ)(hx:x∈realLabels p A):|x|≤2/ε:=by
    have h:=hAway (realMark p x) hx
    rw [realMark_distance hp] at h
    have hD:0<‖(x:ℂ)+I‖:=norm_pos_iff.2 (real_add_I_ne x)
    have hMul:ε*‖(x:ℂ)+I‖≤2:=(le_div_iff₀ hD).1 h
    have hR:|x|≤‖(x:ℂ)+I‖:=by simpa using abs_re_le_norm ((x:ℂ)+I)
    exact (le_div_iff₀ hε).2 (by nlinarith [mul_le_mul_of_nonneg_left hR hε.le])
  exact ⟨⟨-(2/ε),fun x hx=>(abs_le.1 (hAbs x hx)).1⟩,⟨2/ε,fun x hx=>(abs_le.1 (hAbs x hx)).2⟩⟩

/-- General real interval theorem, with the actual infimum/supremum
of the fully open connected bounded set. -/
theorem open_preconnected_real_eq_Ioo {S:Set ℝ}(hO:IsOpen S)(hC:IsPreconnected S)
    (hN:S.Nonempty)(hL:BddBelow S)(hU:BddAbove S) :
    S=Ioo (sInf S) (sSup S)∧sInf S<sSup S := by
  have hIn:S⊆Ioo (sInf S) (sSup S):=by
    intro x hx
    obtain ⟨ε,hε,hBall⟩:=Metric.mem_nhds_iff.1 (hO.mem_nhds hx)
    have hMinus:x-ε/2∈S:=hBall (by
      rw [mem_ball,Real.dist_eq,show x-ε/2-x=-(ε/2) by ring,abs_neg,abs_of_pos (half_pos hε)]
      exact half_lt_self hε)
    have hPlus:x+ε/2∈S:=hBall (by
      rw [mem_ball,Real.dist_eq,show x+ε/2-x=ε/2 by ring,abs_of_pos (half_pos hε)]
      exact half_lt_self hε)
    exact ⟨(csInf_le hL hMinus).trans_lt (by linarith),(show x<x+ε/2 by linarith).trans_le (le_csSup hU hPlus)⟩
  refine ⟨hIn.antisymm ?_,?_⟩
  · intro x hx
    obtain ⟨a,ha,hax⟩:=exists_lt_of_csInf_lt hN hx.1
    obtain ⟨b,hb,hxb⟩:=exists_lt_of_lt_csSup hN hx.2
    exact hC.ordConnected.out ha hb ⟨hax.le,hxb.le⟩
  · obtain ⟨x,hx⟩:=hN
    exact (hIn hx).1.trans (hIn hx).2

/-- Exact real labels for the ENTIRE true ideal flower arc. The
endpoints are inf/sup of its actual labels; no truncation. -/
theorem actual_side_real_interval {p:ℂ}(hp:‖p‖=1){A B:Set ℂ}(HA:CircleSide A)(HB:CircleSide B)
    (hDis:Disjoint A B)(hpB:p∈B) :
    let T:=realLabels p A
    T=Ioo (sInf T) (sSup T)∧sInf T<sSup T∧realMark p '' Ioo (sInf T) (sSup T)=A := by
  let T:=realLabels p A
  have hpA:p∉A:=fun he=>disjoint_left.1 hDis he hpB
  obtain ⟨ε,hε,hAway⟩:=side_away_from_other HA HB hDis hpB
  obtain ⟨hL,hU⟩:=realLabels_bounded hp hε hAway
  obtain ⟨hEq,hLt⟩:=open_preconnected_real_eq_Ioo (realLabels_isOpen hp HA) (realLabels_isPreconnected hp HA hpA)
    (realLabels_nonempty hp HA hpA) hL hU
  refine ⟨hEq,hLt,?_⟩
  change realMark p '' Ioo (sInf T) (sSup T)=A
  rw [←hEq]
  exact realLabels_exact_image hp HA hpA

end GeneralMultibrot.ActualDiskRealLabels
