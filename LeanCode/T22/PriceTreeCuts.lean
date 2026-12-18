import T22.PriceTree

/-! The cuts stage. Both branches, the slot labels and all product
boundaries refer to the original order of the weak stream. -/
noncomputable section
namespace T22.Price.Trees
open Stages
set_option maxHeartbeats 0
set_option maxRecDepth 28000
set_option Elab.async false

private def cutsTree256 : Tree := (.mark 14 15 .terminal .terminal)
private def cutsTree265 : Tree := (.mark 2 7 (.mark 20 21 (.mark 10 17 (.mark 4 10 .terminal .terminal) (.mark 7 15 .terminal (.mark 7 14 .terminal (.mark 0 4 .terminal .terminal)))) (.mark 7 14 .terminal (.mark 7 15 .terminal (.mark 10 17 (.mark 0 4 .terminal .terminal) (.mark 6 7 .terminal (.mark 1 5 .terminal .terminal)))))) (.mark 20 21 (.mark 10 17 (.mark 7 15 .terminal .terminal) (.mark 7 15 .terminal (.mark 7 14 .terminal .terminal))) (.mark 7 15 .terminal (.mark 10 17 (.mark 7 14 .terminal .terminal) (.mark 7 14 .terminal (.mark 6 7 .terminal .terminal))))))
private def cutsTree310 : Tree := (.mark 0 1 (.mark 3 11 (.mark 8 15 (.mark 5 15 .terminal (.mark 3 4 .terminal .terminal)) (.mark 5 15 .terminal .terminal)) (.mark 0 5 .terminal .terminal)) .terminal)
private def cutsTree311 : Tree := (.mark 8 16 (.mark 1 8 (.mark 13 15 .terminal .terminal) (.mark 9 11 (.mark 13 15 (.mark 5 13 (.mark 2 3 .terminal .terminal) (.mark 12 20 .terminal (.mark 1 6 .terminal (.mark 5 6 .terminal .terminal)))) (.mark 12 20 .terminal (.mark 1 6 .terminal (.mark 19 21 .terminal (.mark 18 21 .terminal .terminal))))) (.mark 12 20 .terminal (.mark 1 6 .terminal (.mark 19 21 .terminal (.mark 2 9 .terminal .terminal)))))) (.mark 9 11 (.mark 1 8 .terminal (.mark 12 20 .terminal .terminal)) (.mark 12 20 .terminal (.mark 1 8 .terminal .terminal))))
private def cutsTree331 : Tree := (.mark 3 11 (.mark 16 19 (.mark 14 20 .terminal .terminal) (.mark 14 20 .terminal .terminal)) (.mark 14 20 .terminal (.mark 16 19 .terminal .terminal)))
private def cutsTree337 : Tree := (.mark 2 8 .terminal (.mark 11 18 (.mark 1 5 .terminal (.mark 15 19 .terminal (.mark 11 20 .terminal .terminal))) (.mark 15 19 .terminal (.mark 11 19 .terminal .terminal))))
private def cutsTree348 : Tree := .terminal
private def cutsTree350 : Tree := (.mark 5 14 (.mark 2 3 (.mark 16 20 .terminal .terminal) .terminal) (.mark 4 12 (.mark 2 3 (.mark 6 7 .terminal .terminal) .terminal) (.mark 4 5 .terminal (.mark 12 14 .terminal .terminal))))
private def cutsTree364 : Tree := (.mark 4 11 (.mark 6 13 .terminal .terminal) (.mark 11 18 .terminal .terminal))
private def cutsTree371 : Tree := .terminal
private def cutsTree405 : Tree := .terminal
private def cutsTree411 : Tree := (.mark 13 18 (.mark 4 10 (.mark 10 16 .terminal .terminal) (.mark 11 18 .terminal (.mark 6 12 (.mark 15 20 .terminal .terminal) (.mark 11 12 (.mark 4 5 .terminal (.mark 15 20 .terminal .terminal)) (.mark 15 20 .terminal (.mark 6 7 .terminal .terminal)))))) (.mark 11 12 (.mark 15 20 .terminal (.mark 11 18 .terminal (.mark 4 5 .terminal (.mark 6 12 .terminal .terminal)))) (.mark 6 12 (.mark 15 20 .terminal .terminal) (.mark 15 20 .terminal (.mark 6 7 .terminal (.mark 11 18 .terminal .terminal))))))
private def cutsTree413 : Tree := .terminal
private def cutsTree423 : Tree := (.mark 12 14 (.mark 8 15 .terminal (.mark 14 20 .terminal .terminal)) (.mark 8 15 .terminal .terminal))
private def cutsTree451 : Tree := (.mark 14 15 .terminal .terminal)
private def cutsTree888 : Tree := (.mark 7 14 .terminal (.mark 6 7 .terminal (.mark 5 14 .terminal .terminal)))
private def cutsTree922 : Tree := (.mark 9 18 (.mark 7 14 .terminal (.mark 12 20 (.mark 0 2 (.mark 4 10 .terminal (.mark 2 7 .terminal .terminal)) (.mark 6 7 .terminal (.mark 4 10 .terminal .terminal))) (.mark 4 10 .terminal (.mark 6 7 .terminal (.mark 14 20 .terminal (.mark 15 21 .terminal .terminal)))))) (.mark 7 14 .terminal (.mark 6 7 (.mark 12 20 .terminal (.mark 4 10 .terminal .terminal)) (.mark 14 20 (.mark 12 20 (.mark 4 10 .terminal .terminal) (.mark 4 10 .terminal (.mark 18 21 .terminal .terminal))) (.mark 4 10 .terminal (.mark 18 21 .terminal (.mark 15 21 .terminal (.mark 7 15 .terminal .terminal))))))))
private def cutsTree925 : Tree := (.mark 0 6 .terminal .terminal)
private def cutsTree942 : Tree := (.mark 11 19 (.mark 5 13 (.mark 7 17 .terminal .terminal) (.mark 4 13 .terminal (.mark 2 8 .terminal .terminal))) (.mark 5 13 (.mark 2 8 .terminal (.mark 7 17 .terminal (.mark 17 19 .terminal .terminal))) (.mark 7 17 (.mark 2 8 .terminal .terminal) (.mark 4 13 .terminal (.mark 12 13 .terminal .terminal)))))
private def cutsTree1440 : Tree := (.mark 1 6 (.mark 10 11 .terminal .terminal) (.mark 14 15 .terminal (.mark 16 19 .terminal .terminal)))
private def cutsTree1461 : Tree := (.mark 7 13 .terminal .terminal)
private def cutsTree1462 : Tree := (.mark 7 13 (.mark 11 12 (.mark 19 21 .terminal (.mark 10 11 .terminal (.mark 7 15 .terminal .terminal))) (.mark 19 21 (.mark 1 5 (.mark 15 21 .terminal .terminal) (.mark 14 15 .terminal .terminal)) (.mark 15 16 .terminal (.mark 14 15 .terminal (.mark 7 15 .terminal (.mark 10 11 .terminal .terminal)))))) (.mark 11 12 (.mark 7 15 .terminal .terminal) (.mark 19 21 .terminal (.mark 14 15 .terminal .terminal))))
private def cutsTree1535 : Tree := (.mark 15 21 .terminal .terminal)
private def cutsTree1552 : Tree := (.mark 16 18 (.mark 1 7 (.mark 13 14 (.mark 12 18 .terminal .terminal) (.mark 12 18 .terminal (.mark 0 3 .terminal .terminal))) (.mark 12 18 (.mark 0 1 .terminal .terminal) (.mark 0 1 (.mark 13 14 .terminal .terminal) (.mark 9 16 .terminal (.mark 12 13 .terminal .terminal))))) (.mark 0 3 (.mark 1 7 (.mark 7 16 .terminal .terminal) (.mark 0 1 .terminal .terminal)) (.mark 0 1 (.mark 1 7 .terminal .terminal) (.mark 9 16 .terminal (.mark 12 13 .terminal .terminal)))))
private def cutsTree1558 : Tree := (.mark 13 14 .terminal (.mark 0 6 .terminal .terminal))
private def cutsTree1607 : Tree := (.mark 6 14 .terminal (.mark 1 2 .terminal .terminal))
private def cutsTree1959 : Tree := (.mark 1 8 (.mark 4 12 (.mark 2 11 .terminal (.mark 12 18 .terminal .terminal)) (.mark 2 11 (.mark 1 2 .terminal .terminal) (.mark 12 18 .terminal .terminal))) (.mark 4 12 (.mark 2 11 .terminal .terminal) (.mark 12 18 .terminal .terminal)))
private def cutsTree1962 : Tree := (.mark 3 11 (.mark 4 14 .terminal .terminal) (.mark 4 14 (.mark 6 7 .terminal (.mark 3 13 .terminal (.mark 3 12 .terminal .terminal))) (.mark 0 3 .terminal (.mark 3 12 .terminal (.mark 3 13 .terminal (.mark 2 9 .terminal (.mark 10 18 .terminal (.mark 3 4 .terminal .terminal))))))))
private def cutsTree2013 : Tree := (.mark 18 21 .terminal .terminal)
private def cutsTree2195 : Tree := (.mark 14 21 (.mark 1 8 .terminal (.mark 0 6 (.mark 13 19 .terminal .terminal) (.mark 19 21 .terminal (.mark 7 8 .terminal .terminal)))) .terminal)
private def cutsTree2781 : Tree := .terminal
private def cutsTree2852 : Tree := (.mark 1 8 (.mark 17 20 .terminal .terminal) .terminal)
private def cutsTree2946 : Tree := (.mark 9 11 .terminal .terminal)
private def cutsTree2990 : Tree := (.mark 14 15 .terminal (.mark 9 16 .terminal (.mark 4 5 .terminal .terminal)))
private def cutsTree4004 : Tree := (.mark 4 5 .terminal (.mark 18 21 (.mark 12 20 (.mark 6 7 .terminal (.mark 5 6 .terminal .terminal)) (.mark 6 7 .terminal (.mark 5 6 .terminal .terminal))) (.mark 10 11 (.mark 6 7 .terminal (.mark 5 13 .terminal (.mark 5 6 .terminal .terminal))) (.mark 5 6 .terminal (.mark 6 7 (.mark 1 5 .terminal .terminal) (.mark 5 13 .terminal (.mark 5 11 .terminal .terminal)))))))
private def cutsTree4008 : Tree := (.mark 5 7 .terminal .terminal)
private def cutsTree4013 : Tree := (.mark 13 14 (.mark 4 5 (.mark 15 21 .terminal .terminal) (.mark 6 7 (.mark 15 21 .terminal .terminal) (.mark 5 13 .terminal .terminal))) (.mark 15 21 (.mark 4 5 (.mark 6 7 .terminal .terminal) (.mark 13 20 .terminal (.mark 5 13 .terminal .terminal))) (.mark 4 5 (.mark 6 7 (.mark 13 20 .terminal .terminal) (.mark 10 18 .terminal (.mark 5 13 .terminal (.mark 8 15 .terminal .terminal)))) (.mark 5 13 (.mark 10 11 .terminal (.mark 10 18 .terminal (.mark 8 15 .terminal .terminal))) (.mark 10 18 .terminal (.mark 8 15 .terminal (.mark 13 20 .terminal .terminal)))))))
private def cutsTree4141 : Tree := (.mark 1 5 (.mark 13 20 .terminal (.mark 14 20 .terminal (.mark 8 16 .terminal .terminal))) (.mark 19 20 .terminal (.mark 13 20 .terminal (.mark 14 20 .terminal .terminal))))
private def cutsTree4997 : Tree := (.mark 6 12 .terminal (.mark 11 18 .terminal .terminal))
private def cutsTree5025 : Tree := (.mark 18 20 (.mark 7 14 (.mark 7 16 .terminal (.mark 12 20 .terminal .terminal)) (.mark 12 20 .terminal (.mark 7 16 .terminal (.mark 2 10 .terminal .terminal)))) (.mark 4 5 (.mark 12 20 (.mark 7 14 (.mark 7 16 .terminal .terminal) .terminal) (.mark 2 10 .terminal (.mark 7 16 .terminal .terminal))) (.mark 7 16 (.mark 7 14 .terminal (.mark 17 18 .terminal .terminal)) (.mark 2 10 (.mark 17 18 .terminal (.mark 7 14 .terminal .terminal)) (.mark 17 18 .terminal (.mark 16 18 .terminal (.mark 1 5 .terminal (.mark 5 14 .terminal .terminal))))))))
private def cutsTree5056 : Tree := (.mark 13 20 (.mark 3 11 .terminal (.mark 7 16 .terminal .terminal)) (.mark 7 16 (.mark 3 11 (.mark 18 20 .terminal .terminal) (.mark 1 5 .terminal (.mark 9 16 .terminal .terminal))) (.mark 1 5 (.mark 7 14 .terminal .terminal) (.mark 3 11 .terminal (.mark 7 14 .terminal .terminal)))))
private def cutsTree5162 : Tree := (.mark 3 8 (.mark 10 18 (.mark 15 20 .terminal .terminal) (.mark 2 7 .terminal (.mark 9 16 .terminal (.mark 18 20 .terminal .terminal)))) (.mark 9 16 (.mark 10 18 .terminal (.mark 2 7 .terminal .terminal)) (.mark 2 7 (.mark 10 18 .terminal .terminal) (.mark 1 7 (.mark 10 18 .terminal .terminal) (.mark 18 20 .terminal (.mark 15 20 .terminal .terminal))))))
private def cutsTree5170 : Tree := (.mark 15 16 (.mark 12 19 .terminal .terminal) (.mark 12 19 .terminal .terminal))
private def cutsTree5184 : Tree := (.mark 5 6 (.mark 13 19 .terminal .terminal) (.mark 13 19 .terminal (.mark 15 20 .terminal (.mark 18 21 .terminal (.mark 14 19 .terminal .terminal)))))
private def cutsTree5844 : Tree := (.product 1 19 15 (.mark 15 16 .terminal (.mark 4 5 .terminal (.mark 18 21 .terminal (.mark 0 1 .terminal (.mark 0 2 .terminal (.mark 1 8 .terminal (.mark 2 8 .terminal (.mark 12 18 .terminal (.mark 12 19 .terminal (.mark 19 21 .terminal (.mark 11 17 .terminal (.mark 3 9 .terminal .terminal)))))))))))) (.mark 4 5 .terminal (.mark 15 16 .terminal (.mark 18 21 .terminal (.mark 19 21 .terminal (.mark 2 8 .terminal (.mark 1 8 .terminal (.mark 0 2 .terminal (.mark 0 1 .terminal (.mark 12 18 .terminal (.mark 12 19 .terminal (.mark 11 17 .terminal .terminal))))))))))))
private def cutsTree5890 : Tree := (.mark 8 10 .terminal .terminal)
private def cutsTree5972 : Tree := (.mark 9 10 .terminal .terminal)
private def cutsTree6026 : Tree := (.mark 1 8 (.mark 19 21 .terminal .terminal) (.mark 6 16 .terminal .terminal))
private def cutsTree6039 : Tree := (.mark 4 9 (.mark 13 21 (.mark 6 13 .terminal .terminal) (.mark 4 5 .terminal .terminal)) (.mark 13 21 (.mark 6 13 .terminal .terminal) (.mark 17 20 .terminal .terminal)))
private def cutsTree6040 : Tree := (.mark 7 8 .terminal .terminal)
private def cutsTree6048 : Tree := (.mark 7 15 .terminal (.mark 3 8 (.mark 5 6 .terminal (.mark 1 5 .terminal .terminal)) (.mark 15 21 (.mark 5 6 .terminal (.mark 1 5 .terminal .terminal)) (.mark 5 6 .terminal (.mark 1 5 .terminal .terminal)))))
private def cutsTree6049 : Tree := (.mark 0 5 .terminal .terminal)
private def cutsTree6050 : Tree := (.mark 12 18 .terminal (.mark 9 18 .terminal (.mark 4 12 (.mark 11 18 .terminal .terminal) (.mark 0 4 .terminal .terminal))))
private def cutsTree6051 : Tree := (.mark 5 14 (.mark 9 17 .terminal .terminal) (.mark 16 17 .terminal (.mark 0 4 (.mark 9 17 .terminal .terminal) (.mark 2 8 (.mark 13 14 .terminal .terminal) (.mark 18 20 .terminal (.mark 4 12 .terminal .terminal))))))
private def cutsTree6053 : Tree := (.mark 15 21 .terminal (.mark 1 5 .terminal .terminal))
private def cutsTree6070 : Tree := (.mark 10 19 .terminal .terminal)
private def cutsTree6439 : Tree := (.mark 11 19 (.mark 17 18 .terminal .terminal) (.mark 10 17 .terminal (.mark 5 12 .terminal (.mark 17 21 .terminal (.mark 17 18 .terminal (.mark 6 15 .terminal (.mark 6 7 .terminal .terminal)))))))
private def cutsTree6646 : Tree := (.mark 17 19 .terminal .terminal)
private def cutsTree6647 : Tree := (.mark 10 18 (.mark 15 16 .terminal (.mark 0 3 (.mark 9 16 .terminal .terminal) (.mark 9 16 .terminal .terminal))) (.mark 9 16 (.mark 0 3 .terminal .terminal) (.mark 0 3 .terminal .terminal)))
private def cutsTree6660 : Tree := (.mark 11 18 .terminal (.mark 3 11 (.mark 11 17 (.mark 3 9 (.mark 15 20 (.mark 12 20 .terminal .terminal) (.mark 0 6 .terminal .terminal)) (.mark 15 20 (.mark 12 20 .terminal .terminal) (.mark 16 18 (.mark 8 15 .terminal .terminal) (.mark 9 16 .terminal .terminal)))) (.mark 11 12 .terminal (.mark 16 18 (.mark 0 6 .terminal (.mark 15 20 .terminal .terminal)) (.mark 0 6 .terminal (.mark 1 8 .terminal .terminal))))) (.mark 16 18 (.mark 11 12 .terminal (.mark 0 6 .terminal (.mark 11 17 .terminal .terminal))) (.mark 11 17 (.mark 11 12 .terminal (.mark 15 20 (.mark 12 20 .terminal .terminal) .terminal)) (.mark 11 12 .terminal (.mark 0 4 .terminal .terminal))))))
private def cutsTree6732 : Tree := (.mark 8 16 (.mark 14 20 .terminal (.mark 0 3 .terminal .terminal)) (.mark 0 3 (.mark 16 20 .terminal .terminal) (.mark 10 16 .terminal .terminal)))
private def cutsTree6758 : Tree := (.mark 19 21 .terminal .terminal)
private def cutsTree6919 : Tree := (.mark 16 17 .terminal (.mark 6 12 (.mark 1 5 .terminal .terminal) .terminal))
private def cutsTree6931 : Tree := (.mark 0 1 (.mark 2 9 .terminal .terminal) (.mark 5 6 (.mark 4 5 .terminal .terminal) (.mark 2 9 (.mark 1 5 .terminal (.mark 6 15 .terminal .terminal)) (.mark 6 13 (.mark 14 20 .terminal .terminal) (.mark 6 15 (.mark 14 20 .terminal .terminal) (.mark 1 7 .terminal (.mark 1 8 .terminal (.mark 14 20 .terminal (.mark 4 10 .terminal (.mark 6 7 .terminal .terminal))))))))))
private def cutsTree6966 : Tree := (.mark 8 9 (.mark 11 18 (.mark 7 13 (.mark 7 15 .terminal .terminal) (.mark 7 8 .terminal .terminal)) (.mark 7 8 .terminal (.mark 1 7 .terminal .terminal))) (.mark 7 8 .terminal .terminal))
private def cutsTree6970 : Tree := .terminal
private def cutsTree7057 : Tree := (.mark 18 19 (.mark 13 15 (.mark 7 15 .terminal (.mark 2 8 .terminal .terminal)) (.mark 2 8 (.mark 2 3 .terminal .terminal) (.mark 0 1 .terminal (.mark 10 18 .terminal (.mark 3 11 .terminal .terminal))))) (.mark 13 19 .terminal (.mark 0 1 .terminal (.mark 2 8 .terminal .terminal))))
private def cutsTree7065 : Tree := (.mark 17 21 (.mark 1 6 .terminal .terminal) (.mark 14 21 (.mark 1 6 .terminal .terminal) (.mark 7 17 .terminal (.mark 1 6 .terminal .terminal))))
private def cutsTree7077 : Tree := (.mark 15 20 (.mark 6 13 (.mark 4 11 .terminal .terminal) (.mark 13 20 (.mark 4 11 .terminal .terminal) (.mark 0 1 .terminal (.mark 4 5 .terminal (.mark 2 3 .terminal .terminal))))) .terminal)
private def cutsTree7081 : Tree := (.mark 15 20 .terminal .terminal)
private def cutsTree7138 : Tree := (.mark 8 15 (.mark 11 19 (.mark 12 14 .terminal .terminal) (.mark 14 15 .terminal .terminal)) (.mark 14 15 .terminal (.mark 10 17 (.mark 17 19 .terminal .terminal) (.mark 3 4 .terminal .terminal))))
private def cutsTree7143 : Tree := (.mark 2 9 .terminal .terminal)
private def cutsTree7151 : Tree := (.mark 10 19 .terminal .terminal)
private def cutsTree7153 : Tree := (.mark 12 20 (.mark 8 15 (.mark 15 20 .terminal .terminal) (.mark 15 20 .terminal (.mark 4 5 .terminal (.mark 0 6 .terminal .terminal)))) (.mark 15 20 (.mark 8 15 .terminal (.mark 5 12 .terminal .terminal)) (.mark 8 15 (.mark 0 6 .terminal .terminal) (.mark 3 8 .terminal (.mark 2 7 .terminal .terminal)))))
private def cutsTree7604 : Tree := (.mark 4 9 .terminal .terminal)
private def cutsTree7937 : Tree := (.mark 16 20 (.mark 3 9 (.mark 12 18 (.mark 5 12 .terminal .terminal) (.mark 9 16 .terminal (.mark 1 8 .terminal .terminal))) (.mark 12 18 (.mark 1 8 .terminal (.mark 5 12 .terminal .terminal)) (.mark 1 8 (.mark 1 5 .terminal .terminal) (.mark 5 14 .terminal (.mark 6 15 .terminal (.mark 7 16 .terminal .terminal)))))) (.mark 12 18 (.mark 3 9 (.mark 5 12 .terminal .terminal) (.mark 1 8 .terminal .terminal)) (.mark 3 9 (.mark 13 20 .terminal .terminal) (.mark 13 20 .terminal (.mark 5 14 .terminal .terminal)))))
private def cutsTree7979 : Tree := (.mark 10 11 .terminal .terminal)
private def cutsTree7994 : Tree := (.mark 4 5 (.mark 6 7 (.mark 9 10 (.mark 8 18 .terminal (.mark 8 15 .terminal .terminal)) (.mark 8 15 .terminal (.mark 2 8 .terminal .terminal))) (.mark 8 15 (.mark 2 8 .terminal (.mark 8 18 .terminal .terminal)) (.mark 2 8 (.mark 8 18 .terminal .terminal) (.mark 8 18 .terminal .terminal)))) (.mark 8 15 (.mark 2 8 .terminal .terminal) (.mark 2 8 .terminal .terminal)))
private def cutsTree7999 : Tree := (.mark 17 18 .terminal .terminal)
private def cutsTree8045 : Tree := (.mark 6 7 (.mark 18 20 (.mark 12 18 .terminal .terminal) (.mark 12 18 .terminal .terminal)) (.mark 18 20 (.mark 12 18 (.mark 13 20 .terminal (.mark 3 4 .terminal (.mark 5 13 .terminal (.mark 4 5 .terminal (.mark 4 12 .terminal .terminal))))) (.mark 4 5 .terminal (.mark 15 21 .terminal (.mark 1 5 .terminal (.mark 3 4 .terminal .terminal))))) (.mark 13 20 (.mark 4 5 .terminal .terminal) (.mark 15 21 .terminal (.mark 15 20 .terminal (.mark 8 15 .terminal .terminal))))))
private def cutsTree8052 : Tree := (.mark 9 10 (.mark 8 15 .terminal .terminal) (.mark 8 15 (.mark 1 8 .terminal .terminal) (.mark 5 14 .terminal .terminal)))
private def cutsTree8075 : Tree := (.mark 14 21 (.mark 18 21 (.mark 5 14 .terminal .terminal) (.mark 1 5 (.mark 5 14 .terminal .terminal) (.mark 9 10 .terminal .terminal))) (.mark 1 5 (.mark 5 14 .terminal (.mark 9 10 .terminal .terminal)) (.mark 0 1 .terminal (.mark 1 2 .terminal .terminal))))
private def cutsTree8413 : Tree := (.mark 11 18 .terminal (.mark 8 9 (.mark 4 11 .terminal (.mark 9 18 .terminal .terminal)) (.mark 4 11 .terminal (.mark 16 18 .terminal .terminal))))
private def cutsTree8734 : Tree := (.mark 8 17 (.mark 3 11 (.mark 0 6 .terminal .terminal) (.mark 0 6 .terminal .terminal)) (.mark 0 6 (.mark 3 11 .terminal .terminal) (.mark 12 21 (.mark 7 8 .terminal (.mark 3 11 (.mark 15 17 .terminal .terminal) .terminal)) (.mark 11 12 .terminal (.mark 7 8 .terminal .terminal)))))
private def cutsTree8871 : Tree := .terminal
private def cutsTree9217 : Tree := (.mark 5 12 .terminal .terminal)
private def cutsTree9970 : Tree := (.mark 12 20 .terminal .terminal)
private def cutsTree10171 : Tree := (.mark 16 19 .terminal .terminal)
private def cutsTree10245 : Tree := (.mark 14 15 .terminal .terminal)
private def cutsTree10249 : Tree := (.mark 19 21 .terminal (.mark 2 11 .terminal (.mark 17 19 .terminal .terminal)))
private def cutsTree10269 : Tree := (.mark 19 21 .terminal (.mark 4 12 .terminal .terminal))
private def cutsTree10271 : Tree := (.mark 10 18 .terminal .terminal)
private def cutsTree10356 : Tree := (.mark 0 3 .terminal .terminal)
private def cutsTree10377 : Tree := (.mark 11 17 .terminal (.mark 15 21 (.mark 13 20 .terminal .terminal) (.mark 9 17 .terminal (.mark 13 20 .terminal .terminal))))
private def cutsTree10397 : Tree := (.mark 0 5 (.mark 2 8 .terminal .terminal) (.mark 2 8 .terminal .terminal))
private def cutsTree10402 : Tree := (.mark 8 16 .terminal (.mark 8 15 .terminal (.mark 5 14 .terminal .terminal)))
private def cutsTree10404 : Tree := (.mark 2 10 (.mark 7 16 (.mark 1 6 .terminal (.mark 16 20 (.mark 17 18 .terminal .terminal) .terminal)) (.mark 0 3 .terminal (.mark 1 9 .terminal (.mark 6 7 .terminal .terminal)))) (.mark 0 3 (.mark 7 16 .terminal .terminal) (.mark 8 17 (.mark 7 16 (.mark 1 6 .terminal .terminal) .terminal) (.mark 1 9 (.mark 7 16 (.mark 16 20 .terminal .terminal) (.mark 0 4 .terminal .terminal)) (.mark 17 18 .terminal (.mark 1 6 .terminal (.mark 0 4 .terminal .terminal)))))))
private def cutsTree10414 : Tree := (.mark 13 15 .terminal .terminal)
private def cutsTree10423 : Tree := (.mark 16 19 .terminal .terminal)
private def cutsTree12039 : Tree := (.mark 13 21 (.mark 0 4 .terminal .terminal) (.mark 8 17 .terminal .terminal))
private def cutsTree12042 : Tree := (.mark 3 11 (.mark 11 12 .terminal (.mark 0 6 .terminal .terminal)) (.mark 0 6 (.mark 11 18 .terminal (.mark 4 11 .terminal (.mark 11 12 .terminal (.mark 11 17 .terminal .terminal)))) (.mark 11 18 .terminal (.mark 4 11 (.mark 6 13 .terminal .terminal) (.mark 11 17 .terminal (.mark 6 13 .terminal .terminal))))))
private def cutsTree12175 : Tree := (.mark 10 17 (.mark 6 16 .terminal .terminal) .terminal)
private def cutsTree12233 : Tree := (.mark 12 20 (.mark 4 12 .terminal (.mark 0 2 .terminal .terminal)) (.mark 11 12 .terminal (.mark 4 12 .terminal .terminal)))
private def cutsTree12240 : Tree := (.mark 0 6 .terminal .terminal)
private def cutsTree12266 : Tree := (.mark 18 19 .terminal (.mark 17 18 (.mark 6 15 .terminal .terminal) (.mark 0 2 (.mark 6 15 (.mark 13 15 .terminal .terminal) (.mark 9 18 .terminal .terminal)) (.mark 6 15 (.mark 13 15 .terminal .terminal) (.mark 5 12 .terminal (.mark 0 5 .terminal .terminal))))))
private def cutsTree12270 : Tree := (.mark 16 19 .terminal (.mark 3 9 .terminal .terminal))
private def cutsTree12271 : Tree := (.mark 9 17 (.mark 2 7 (.mark 17 20 .terminal .terminal) (.mark 3 9 .terminal .terminal)) .terminal)
private def cutsTree12364 : Tree := (.mark 16 17 .terminal .terminal)
private def cutsTree12370 : Tree := (.mark 9 10 .terminal .terminal)
private def cutsTree12371 : Tree := (.mark 1 2 (.mark 2 9 .terminal (.mark 5 6 .terminal (.mark 9 10 .terminal .terminal))) (.mark 5 6 (.mark 2 9 .terminal .terminal) (.mark 2 9 .terminal (.mark 8 14 .terminal .terminal))))
private def cutsTree12439 : Tree := (.mark 17 19 (.mark 0 4 (.mark 1 9 .terminal .terminal) (.mark 15 19 .terminal (.mark 1 9 .terminal .terminal))) (.mark 1 9 (.mark 15 19 (.mark 14 15 .terminal (.mark 5 14 .terminal .terminal)) (.mark 5 14 .terminal (.mark 13 14 .terminal (.mark 14 20 .terminal .terminal)))) (.mark 5 14 .terminal (.mark 0 4 (.mark 13 14 .terminal (.mark 14 20 .terminal (.mark 15 19 .terminal .terminal))) (.mark 14 20 .terminal (.mark 13 14 .terminal (.mark 0 1 .terminal .terminal)))))))
private def cutsTree12565 : Tree := (.mark 14 16 .terminal .terminal)
private def cutsTree12990 : Tree := (.mark 14 19 .terminal .terminal)
private def cutsTree13333 : Tree := (.mark 5 12 (.mark 14 15 .terminal .terminal) .terminal)
private def cutsTree13379 : Tree := (.product 11 16 13 (.mark 1 7 (.mark 0 1 (.mark 0 4 .terminal .terminal) (.mark 11 20 (.mark 4 15 .terminal .terminal) (.mark 20 21 .terminal (.mark 7 17 .terminal .terminal)))) (.mark 11 20 (.mark 7 17 .terminal (.mark 0 1 .terminal .terminal)) (.mark 7 17 .terminal (.mark 20 21 .terminal .terminal)))) (.mark 0 1 (.mark 0 4 .terminal .terminal) (.mark 11 20 (.mark 1 7 .terminal .terminal) (.mark 20 21 .terminal (.mark 17 21 .terminal .terminal)))))
private def cutsTree13408 : Tree := (.mark 12 13 .terminal (.mark 6 15 (.mark 15 16 .terminal (.mark 15 21 .terminal (.mark 3 10 .terminal (.mark 3 9 .terminal (.mark 18 20 .terminal (.mark 11 18 .terminal (.mark 7 8 .terminal (.mark 2 8 .terminal .terminal)))))))) (.mark 15 21 .terminal (.mark 15 16 .terminal (.mark 7 8 .terminal (.mark 3 10 .terminal (.mark 3 9 .terminal (.mark 11 18 (.mark 8 17 .terminal .terminal) (.mark 8 17 .terminal .terminal)))))))))
private def cutsTree13723 : Tree := .terminal
private def cutsTree13725 : Tree := (.mark 7 8 .terminal .terminal)
private def cutsTree13733 : Tree := (.mark 3 11 .terminal .terminal)
private def cutsTree13738 : Tree := (.mark 3 10 .terminal .terminal)
private def cutsTree13740 : Tree := .terminal
private def cutsTree13842 : Tree := (.mark 1 8 (.mark 11 19 .terminal .terminal) (.mark 11 19 (.mark 19 20 .terminal (.mark 14 19 .terminal .terminal)) (.mark 5 11 (.mark 19 20 .terminal (.mark 7 13 .terminal .terminal)) (.mark 16 21 (.mark 10 11 .terminal .terminal) (.mark 10 11 .terminal (.mark 7 13 .terminal (.mark 14 19 .terminal .terminal)))))))
private def cutsTree13845 : Tree := (.mark 5 11 (.mark 16 20 (.mark 11 19 (.mark 14 19 .terminal .terminal) (.mark 14 19 (.mark 1 5 .terminal .terminal) (.mark 6 14 .terminal .terminal))) (.mark 11 19 (.mark 6 14 .terminal .terminal) (.mark 6 14 (.mark 1 8 .terminal .terminal) (.mark 1 5 .terminal (.mark 12 19 .terminal (.mark 19 21 .terminal .terminal)))))) (.mark 6 14 (.mark 14 19 (.mark 1 8 .terminal .terminal) (.mark 1 5 .terminal .terminal)) (.mark 16 20 (.mark 1 5 .terminal (.mark 19 21 .terminal (.mark 6 12 .terminal .terminal))) (.mark 1 5 (.mark 1 8 .terminal .terminal) (.mark 6 12 .terminal (.mark 12 19 .terminal .terminal))))))
private def cutsTree14032 : Tree := (.mark 0 1 .terminal .terminal)
private def cutsTree14042 : Tree := (.mark 11 18 (.mark 17 21 .terminal .terminal) (.mark 17 21 .terminal .terminal))
private def cutsTree14058 : Tree := (.mark 6 7 (.mark 12 19 .terminal .terminal) (.mark 7 15 .terminal (.mark 15 17 .terminal .terminal)))
private def cutsTree14064 : Tree := (.mark 14 21 .terminal .terminal)
private def cutsTree14099 : Tree := (.mark 11 18 .terminal .terminal)
private def cutsTree14101 : Tree := (.mark 7 13 .terminal .terminal)
private def cutsTree14162 : Tree := (.mark 9 15 (.mark 1 5 (.mark 5 13 .terminal (.mark 6 13 .terminal .terminal)) (.mark 5 13 (.mark 1 8 .terminal .terminal) (.mark 13 20 .terminal (.mark 1 8 .terminal (.mark 11 12 .terminal .terminal))))) (.mark 3 9 .terminal (.mark 1 8 .terminal .terminal)))
private def cutsTree14187 : Tree := (.mark 11 19 .terminal .terminal)
private def cutsTree14195 : Tree := (.mark 18 21 (.mark 11 13 .terminal (.mark 5 6 .terminal .terminal)) (.mark 5 6 (.mark 6 13 .terminal (.mark 11 13 .terminal .terminal)) (.mark 11 13 (.mark 6 13 .terminal (.mark 7 8 .terminal .terminal)) (.mark 6 14 .terminal (.mark 3 8 .terminal (.mark 6 7 .terminal .terminal))))))
private def cutsTree14206 : Tree := (.mark 14 20 .terminal (.mark 10 17 .terminal (.mark 9 10 .terminal .terminal)))
private def cutsTree14223 : Tree := (.mark 6 7 (.mark 12 20 (.mark 6 14 .terminal .terminal) (.mark 3 10 .terminal .terminal)) .terminal)
private def cutsTree14233 : Tree := .terminal
private def cutsTree14266 : Tree := (.mark 9 11 .terminal .terminal)
private def cutsTree14292 : Tree := (.mark 10 16 (.mark 13 14 .terminal .terminal) (.mark 13 14 .terminal .terminal))
private def cutsTree14773 : Tree := (.mark 5 14 .terminal (.mark 8 15 (.mark 8 17 .terminal (.mark 11 19 .terminal .terminal)) (.mark 0 3 .terminal .terminal)))
private def cutsTree14825 : Tree := (.mark 7 17 .terminal .terminal)
private def cutsTree15136 : Tree := (.mark 2 9 .terminal .terminal)
private def cutsTree15395 : Tree := (.mark 0 1 (.mark 0 5 .terminal (.mark 1 7 .terminal .terminal)) (.mark 2 9 (.mark 0 5 .terminal .terminal) (.mark 16 19 .terminal (.mark 2 3 .terminal .terminal))))
private def cutsTree15401 : Tree := (.mark 6 7 (.mark 7 17 .terminal .terminal) .terminal)
private def cutsTree15403 : Tree := (.mark 13 19 .terminal .terminal)
private def cutsTree15457 : Tree := (.mark 10 18 (.mark 0 2 .terminal .terminal) (.mark 0 2 .terminal .terminal))
private def cutsTree15500 : Tree := (.mark 6 15 .terminal (.mark 0 6 .terminal .terminal))
private def cutsTree15517 : Tree := (.mark 10 17 (.mark 0 5 .terminal .terminal) (.mark 0 5 .terminal (.mark 19 21 .terminal (.mark 17 21 .terminal .terminal))))
private def cutsTree15520 : Tree := .terminal
private def cutsTree15556 : Tree := (.mark 19 21 .terminal .terminal)
private def cutsTree15572 : Tree := (.mark 9 18 .terminal .terminal)
private def cutsTree15587 : Tree := (.mark 6 13 .terminal .terminal)
private def cutsTree15591 : Tree := (.mark 11 12 .terminal .terminal)
private def cutsTree15600 : Tree := (.mark 7 8 .terminal (.mark 7 13 .terminal .terminal))
private def cutsTree15608 : Tree := (.mark 18 19 (.mark 0 6 .terminal (.mark 0 3 .terminal .terminal)) (.mark 0 6 (.mark 5 14 .terminal (.mark 14 19 .terminal .terminal)) (.mark 0 3 .terminal (.mark 8 18 .terminal .terminal))))
private def cutsTree15614 : Tree := (.mark 18 19 (.mark 2 8 .terminal .terminal) (.mark 6 7 .terminal (.mark 6 14 .terminal .terminal)))
private def cutsTree15640 : Tree := (.mark 4 11 (.mark 8 17 .terminal (.mark 1 8 .terminal .terminal)) (.mark 16 18 .terminal (.mark 1 8 .terminal .terminal)))
private def cutsTree15643 : Tree := (.mark 16 20 (.mark 9 19 (.mark 6 7 .terminal .terminal) (.mark 6 7 .terminal .terminal)) (.mark 5 6 (.mark 9 19 .terminal .terminal) (.mark 6 7 .terminal (.mark 0 1 .terminal (.mark 6 15 .terminal (.mark 3 9 .terminal .terminal))))))

def cuts : Bank := [
  (256,cutsTree256),
  (265,cutsTree265),
  (310,cutsTree310),
  (311,cutsTree311),
  (331,cutsTree331),
  (337,cutsTree337),
  (348,cutsTree348),
  (350,cutsTree350),
  (364,cutsTree364),
  (371,cutsTree371),
  (405,cutsTree405),
  (411,cutsTree411),
  (413,cutsTree413),
  (423,cutsTree423),
  (451,cutsTree451),
  (888,cutsTree888),
  (922,cutsTree922),
  (925,cutsTree925),
  (942,cutsTree942),
  (1440,cutsTree1440),
  (1461,cutsTree1461),
  (1462,cutsTree1462),
  (1535,cutsTree1535),
  (1552,cutsTree1552),
  (1558,cutsTree1558),
  (1607,cutsTree1607),
  (1959,cutsTree1959),
  (1962,cutsTree1962),
  (2013,cutsTree2013),
  (2195,cutsTree2195),
  (2781,cutsTree2781),
  (2852,cutsTree2852),
  (2946,cutsTree2946),
  (2990,cutsTree2990),
  (4004,cutsTree4004),
  (4008,cutsTree4008),
  (4013,cutsTree4013),
  (4141,cutsTree4141),
  (4997,cutsTree4997),
  (5025,cutsTree5025),
  (5056,cutsTree5056),
  (5162,cutsTree5162),
  (5170,cutsTree5170),
  (5184,cutsTree5184),
  (5844,cutsTree5844),
  (5890,cutsTree5890),
  (5972,cutsTree5972),
  (6026,cutsTree6026),
  (6039,cutsTree6039),
  (6040,cutsTree6040),
  (6048,cutsTree6048),
  (6049,cutsTree6049),
  (6050,cutsTree6050),
  (6051,cutsTree6051),
  (6053,cutsTree6053),
  (6070,cutsTree6070),
  (6439,cutsTree6439),
  (6646,cutsTree6646),
  (6647,cutsTree6647),
  (6660,cutsTree6660),
  (6732,cutsTree6732),
  (6758,cutsTree6758),
  (6919,cutsTree6919),
  (6931,cutsTree6931),
  (6966,cutsTree6966),
  (6970,cutsTree6970),
  (7057,cutsTree7057),
  (7065,cutsTree7065),
  (7077,cutsTree7077),
  (7081,cutsTree7081),
  (7138,cutsTree7138),
  (7143,cutsTree7143),
  (7151,cutsTree7151),
  (7153,cutsTree7153),
  (7604,cutsTree7604),
  (7937,cutsTree7937),
  (7979,cutsTree7979),
  (7994,cutsTree7994),
  (7999,cutsTree7999),
  (8045,cutsTree8045),
  (8052,cutsTree8052),
  (8075,cutsTree8075),
  (8413,cutsTree8413),
  (8734,cutsTree8734),
  (8871,cutsTree8871),
  (9217,cutsTree9217),
  (9970,cutsTree9970),
  (10171,cutsTree10171),
  (10245,cutsTree10245),
  (10249,cutsTree10249),
  (10269,cutsTree10269),
  (10271,cutsTree10271),
  (10356,cutsTree10356),
  (10377,cutsTree10377),
  (10397,cutsTree10397),
  (10402,cutsTree10402),
  (10404,cutsTree10404),
  (10414,cutsTree10414),
  (10423,cutsTree10423),
  (12039,cutsTree12039),
  (12042,cutsTree12042),
  (12175,cutsTree12175),
  (12233,cutsTree12233),
  (12240,cutsTree12240),
  (12266,cutsTree12266),
  (12270,cutsTree12270),
  (12271,cutsTree12271),
  (12364,cutsTree12364),
  (12370,cutsTree12370),
  (12371,cutsTree12371),
  (12439,cutsTree12439),
  (12565,cutsTree12565),
  (12990,cutsTree12990),
  (13333,cutsTree13333),
  (13379,cutsTree13379),
  (13408,cutsTree13408),
  (13723,cutsTree13723),
  (13725,cutsTree13725),
  (13733,cutsTree13733),
  (13738,cutsTree13738),
  (13740,cutsTree13740),
  (13842,cutsTree13842),
  (13845,cutsTree13845),
  (14032,cutsTree14032),
  (14042,cutsTree14042),
  (14058,cutsTree14058),
  (14064,cutsTree14064),
  (14099,cutsTree14099),
  (14101,cutsTree14101),
  (14162,cutsTree14162),
  (14187,cutsTree14187),
  (14195,cutsTree14195),
  (14206,cutsTree14206),
  (14223,cutsTree14223),
  (14233,cutsTree14233),
  (14266,cutsTree14266),
  (14292,cutsTree14292),
  (14773,cutsTree14773),
  (14825,cutsTree14825),
  (15136,cutsTree15136),
  (15395,cutsTree15395),
  (15401,cutsTree15401),
  (15403,cutsTree15403),
  (15457,cutsTree15457),
  (15500,cutsTree15500),
  (15517,cutsTree15517),
  (15520,cutsTree15520),
  (15556,cutsTree15556),
  (15572,cutsTree15572),
  (15587,cutsTree15587),
  (15591,cutsTree15591),
  (15600,cutsTree15600),
  (15608,cutsTree15608),
  (15614,cutsTree15614),
  (15640,cutsTree15640),
  (15643,cutsTree15643)]

theorem cutsSize : cuts.length = 156 ∧ Entries cuts = 1085 := by decide +kernel

theorem cutsCovered : Covered cuts after_charts after_cuts = true := by decide +kernel

theorem cutsOpen {n : ℕ} (h : Due cuts n) :
    Window after_charts after_cuts n Census.weak.size := close cutsCovered h

end T22.Price.Trees
#print axioms T22.Price.Trees.cutsOpen
