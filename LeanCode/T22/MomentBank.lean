import T22.MomentData0
import T22.MomentData1
import T22.MomentData2
import T22.MomentData3
import T22.MomentData4
import T22.MomentDataBox
import T22.Nine

/-! There are 100 comparison inputs and 10 box inputs.
Several positions in the list of labelled conditions share a receipt. -/
noncomputable section
namespace T22.Moment
open Endgame
set_option maxRecDepth 4096

structure Checked where
  receipt : Receipt
  valid : receipt.accept = true

def items : Row → List Checked
  | .r262 => [
    ⟨receipt8, verified8⟩,
    ⟨receipt9, verified9⟩,
    ⟨receipt10, verified10⟩,
    ⟨receipt11, verified11⟩,
    ⟨receipt12, verified12⟩,
    ⟨receipt13, verified13⟩,
    ⟨receipt14, verified14⟩,
    ⟨receipt32, verified32⟩,
    ⟨receipt33, verified33⟩,
    ⟨receipt34, verified34⟩,
    ⟨receipt56, verified56⟩,
    ⟨receipt56, verified56⟩,
    ⟨receipt58, verified58⟩,
    ⟨receipt58, verified58⟩,
    ⟨receipt83, verified83⟩,
    ⟨receipt83, verified83⟩,
    ⟨receipt84, verified84⟩,
    ⟨receipt84, verified84⟩,
    ⟨receipt88, verified88⟩,
    ⟨receipt89, verified89⟩,
    ⟨receipt90, verified90⟩,
    ⟨receipt101, verified101⟩,
    ⟨receipt101, verified101⟩,
    ⟨receipt102, verified102⟩,
    ⟨receipt102, verified102⟩,
    ⟨receipt105, verified105⟩,
    ⟨receipt105, verified105⟩,
    ⟨receipt106, verified106⟩,
    ⟨receipt106, verified106⟩,
    ⟨receipt107, verified107⟩,
    ⟨receipt107, verified107⟩,
    ⟨receipt108, verified108⟩,
    ⟨receipt108, verified108⟩]
  | .r264 => [
    ⟨receipt15, verified15⟩,
    ⟨receipt16, verified16⟩,
    ⟨receipt17, verified17⟩,
    ⟨receipt18, verified18⟩,
    ⟨receipt19, verified19⟩,
    ⟨receipt20, verified20⟩,
    ⟨receipt21, verified21⟩,
    ⟨receipt22, verified22⟩,
    ⟨receipt26, verified26⟩,
    ⟨receipt26, verified26⟩,
    ⟨receipt27, verified27⟩,
    ⟨receipt27, verified27⟩,
    ⟨receipt35, verified35⟩,
    ⟨receipt36, verified36⟩,
    ⟨receipt37, verified37⟩,
    ⟨receipt38, verified38⟩,
    ⟨receipt41, verified41⟩,
    ⟨receipt42, verified42⟩,
    ⟨receipt42, verified42⟩,
    ⟨receipt43, verified43⟩,
    ⟨receipt44, verified44⟩,
    ⟨receipt45, verified45⟩,
    ⟨receipt45, verified45⟩,
    ⟨receipt46, verified46⟩,
    ⟨receipt46, verified46⟩,
    ⟨receipt47, verified47⟩,
    ⟨receipt47, verified47⟩,
    ⟨receipt48, verified48⟩,
    ⟨receipt48, verified48⟩,
    ⟨receipt54, verified54⟩,
    ⟨receipt54, verified54⟩,
    ⟨receipt55, verified55⟩,
    ⟨receipt55, verified55⟩,
    ⟨receipt57, verified57⟩,
    ⟨receipt57, verified57⟩,
    ⟨receipt59, verified59⟩,
    ⟨receipt59, verified59⟩,
    ⟨receipt60, verified60⟩,
    ⟨receipt60, verified60⟩,
    ⟨receipt61, verified61⟩,
    ⟨receipt61, verified61⟩,
    ⟨receipt62, verified62⟩,
    ⟨receipt62, verified62⟩,
    ⟨receipt63, verified63⟩,
    ⟨receipt63, verified63⟩,
    ⟨receipt64, verified64⟩,
    ⟨receipt64, verified64⟩,
    ⟨receipt65, verified65⟩,
    ⟨receipt65, verified65⟩,
    ⟨receipt66, verified66⟩,
    ⟨receipt66, verified66⟩,
    ⟨receipt68, verified68⟩,
    ⟨receipt68, verified68⟩,
    ⟨receipt69, verified69⟩,
    ⟨receipt69, verified69⟩,
    ⟨receipt70, verified70⟩,
    ⟨receipt70, verified70⟩,
    ⟨receipt71, verified71⟩,
    ⟨receipt71, verified71⟩,
    ⟨receipt78, verified78⟩,
    ⟨receipt78, verified78⟩,
    ⟨receipt87, verified87⟩,
    ⟨receipt91, verified91⟩,
    ⟨receipt92, verified92⟩,
    ⟨receipt93, verified93⟩,
    ⟨receipt97, verified97⟩,
    ⟨receipt97, verified97⟩,
    ⟨receipt98, verified98⟩,
    ⟨receipt98, verified98⟩,
    ⟨receipt99, verified99⟩,
    ⟨receipt99, verified99⟩,
    ⟨receipt100, verified100⟩,
    ⟨receipt100, verified100⟩,
    ⟨receipt103, verified103⟩,
    ⟨receipt103, verified103⟩,
    ⟨receipt104, verified104⟩,
    ⟨receipt104, verified104⟩,
    ⟨receipt109, verified109⟩,
    ⟨receipt109, verified109⟩]
  | .r454 => [
    ⟨receipt3, verified3⟩]
  | .r455 => [
    ⟨receipt0, verified0⟩,
    ⟨receipt23, verified23⟩,
    ⟨receipt24, verified24⟩,
    ⟨receipt25, verified25⟩,
    ⟨receipt39, verified39⟩,
    ⟨receipt40, verified40⟩]
  | .r5997 => [
    ⟨receipt50, verified50⟩]
  | .r10154 => [
    ⟨receipt49, verified49⟩]
  | .r12272 => [
    ⟨receipt2, verified2⟩]
  | .r12279 => [
    ⟨receipt4, verified4⟩,
    ⟨receipt5, verified5⟩,
    ⟨receipt6, verified6⟩,
    ⟨receipt7, verified7⟩,
    ⟨receipt28, verified28⟩,
    ⟨receipt29, verified29⟩,
    ⟨receipt30, verified30⟩,
    ⟨receipt31, verified31⟩,
    ⟨receipt51, verified51⟩,
    ⟨receipt51, verified51⟩,
    ⟨receipt51, verified51⟩,
    ⟨receipt51, verified51⟩,
    ⟨receipt52, verified52⟩,
    ⟨receipt52, verified52⟩,
    ⟨receipt52, verified52⟩,
    ⟨receipt52, verified52⟩,
    ⟨receipt53, verified53⟩,
    ⟨receipt53, verified53⟩,
    ⟨receipt53, verified53⟩,
    ⟨receipt53, verified53⟩,
    ⟨receipt67, verified67⟩,
    ⟨receipt67, verified67⟩,
    ⟨receipt67, verified67⟩,
    ⟨receipt67, verified67⟩,
    ⟨receipt72, verified72⟩,
    ⟨receipt72, verified72⟩,
    ⟨receipt72, verified72⟩,
    ⟨receipt72, verified72⟩,
    ⟨receipt73, verified73⟩,
    ⟨receipt73, verified73⟩,
    ⟨receipt73, verified73⟩,
    ⟨receipt73, verified73⟩,
    ⟨receipt74, verified74⟩,
    ⟨receipt74, verified74⟩,
    ⟨receipt74, verified74⟩,
    ⟨receipt74, verified74⟩,
    ⟨receipt75, verified75⟩,
    ⟨receipt75, verified75⟩,
    ⟨receipt75, verified75⟩,
    ⟨receipt75, verified75⟩,
    ⟨receipt76, verified76⟩,
    ⟨receipt76, verified76⟩,
    ⟨receipt76, verified76⟩,
    ⟨receipt76, verified76⟩,
    ⟨receipt77, verified77⟩,
    ⟨receipt77, verified77⟩,
    ⟨receipt77, verified77⟩,
    ⟨receipt77, verified77⟩,
    ⟨receipt79, verified79⟩,
    ⟨receipt79, verified79⟩,
    ⟨receipt80, verified80⟩,
    ⟨receipt80, verified80⟩,
    ⟨receipt81, verified81⟩,
    ⟨receipt81, verified81⟩,
    ⟨receipt82, verified82⟩,
    ⟨receipt82, verified82⟩,
    ⟨receipt82, verified82⟩,
    ⟨receipt82, verified82⟩,
    ⟨receipt85, verified85⟩,
    ⟨receipt85, verified85⟩,
    ⟨receipt85, verified85⟩,
    ⟨receipt85, verified85⟩,
    ⟨receipt86, verified86⟩,
    ⟨receipt94, verified94⟩,
    ⟨receipt94, verified94⟩,
    ⟨receipt95, verified95⟩,
    ⟨receipt95, verified95⟩,
    ⟨receipt96, verified96⟩,
    ⟨receipt96, verified96⟩]
  | .r12280 => [
    ⟨receipt1, verified1⟩]

theorem sizes : ∀ r : Row, r.rules.length = (items r).length
  | .r262 => rfl
  | .r264 => rfl
  | .r454 => rfl
  | .r455 => rfl
  | .r5997 => rfl
  | .r10154 => rfl
  | .r12272 => rfl
  | .r12279 => rfl
  | .r12280 => rfl

def jobs (r : Row) := r.rules.zip (items r)

theorem assigned {r : Row} {c : Condition} (h : c ∈ r.rules) :
    ∃ a, (c,a) ∈ jobs r :=
  have e : (jobs r).map Prod.fst = r.rules :=
    List.map_fst_zip (sizes r).le
  have hm : c ∈ (jobs r).map Prod.fst := e.symm ▸ h
  let ⟨p,hp,he⟩ := List.mem_map.mp hm
  ⟨p.2, he ▸ hp⟩

end T22.Moment
